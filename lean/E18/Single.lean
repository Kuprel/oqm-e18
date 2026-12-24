module

public import E18.Info
public import E18.Source
public import E18.Bsc

/-!
# The erasure channel is less noisy than the symmetric channel

Let `Z` and `J` be the latent bit `L` sent through the erasure channel `WZ` (erasure probability
1/2) and through the symmetric channel `WJ` (crossover 1/5), independently of everything else given
`L` (`hfac`). Then `I(A; J | C) ≤ I(A; Z | C)` for all variables `A` and `C`.

Proof, for each value of `C` (`condEnt_eq_sum` turns `cmi` into a mean over `C`):
* erasure: `I(A; Z) = I(A; L)/2`, because `Z` shows `L` half the time and nothing otherwise;
* symmetric channel: `I(A; J) ≤ (3/5)² I(A; L)`. Writing `x_a = P(L = 1 | A = a)` and `h` for the
  binary entropy, `I(A; J) = h(1/5 + 3/5 E x_a) − E h(1/5 + 3/5 x_a)` and
  `I(A; L) = h(E x_a) − E h(x_a)`, so this is `sdpi`;
* `9/25 ≤ 1/2` and `I(A; L) ≥ 0`.
-/

open Real Finset

@[expose] public noncomputable section
namespace E18

variable {Ω : Type*} [Fintype Ω] {α γ : Type*} [DecidableEq α] [DecidableEq γ]

namespace SingleAux

theorem WJ00 : WJ 0 0 = 4/5 := by simp [WJ]
theorem WJ01 : WJ 0 1 = 1/5 := by simp [WJ]
theorem WJ10 : WJ 1 0 = 1/5 := by simp [WJ]
theorem WJ11 : WJ 1 1 = 4/5 := by simp [WJ]
theorem WZ00 : WZ 0 0 = 1/2 := by simp [WZ]
theorem WZ01 : WZ 0 1 = 0 := by simp [WZ]
theorem WZ02 : WZ 0 2 = 1/2 := by simp [WZ]
theorem WZ10 : WZ 1 0 = 0 := by simp [WZ]
theorem WZ11 : WZ 1 1 = 1/2 := by simp [WZ]
theorem WZ12 : WZ 1 2 = 1/2 := by simp [WZ]

/-- `sum_comp` over any finset containing the values of `X`. -/
theorem sum_comp_sub {κ : Type*} [DecidableEq κ] (μ : FinProb Ω) (X : Ω → κ) (f : κ → ℝ)
    (S : Finset κ) (hS : ∀ ω, X ω ∈ S) :
    ∑ ω, μ.w ω * f (X ω) = ∑ a ∈ S, law μ X a * f a := by
  rw [sum_comp μ X f]
  refine Finset.sum_subset (fun a ha => ?_) (fun a _ ha => ?_)
  · obtain ⟨ω, -, rfl⟩ := Finset.mem_image.1 ha
    exact hS ω
  · rw [law_eq_zero μ X ha, zero_mul]

/-- Summing out a variable `K`. -/
theorem sum_law_out {κ τ β : Type*} [DecidableEq κ] [DecidableEq τ] [DecidableEq β]
    (μ : FinProb Ω) (K : Ω → κ) (S : Finset κ) (hS : ∀ ω, K ω ∈ S) (X : Ω → τ) (t : κ → τ)
    (Y : Ω → β) (y : β) (h : ∀ ω k, X ω = t k ↔ K ω = k ∧ Y ω = y) :
    ∑ k ∈ S, law μ X (t k) = law μ Y y := by
  unfold law
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ => ?_
  simp only [h ω, ite_and]
  rw [Finset.sum_ite_eq, ite_eq_left (hS ω)]

theorem law_two {β : Type*} [DecidableEq β] (μ : FinProb Ω) (L : Ω → Fin 2) (Y : Ω → β)
    (y : β) :
    law μ (fun ω => (L ω, Y ω)) (0, y) + law μ (fun ω => (L ω, Y ω)) (1, y) = law μ Y y := by
  have h := sum_law_out μ L univ (fun ω => mem_univ _) (fun ω => (L ω, Y ω)) (fun l => (l, y))
    Y y (fun _ _ => Iff.of_eq (Prod.mk.injEq _ _ _ _))
  rw [Fin.sum_univ_two] at h
  exact h

/-- The means of functions of `(A, C, L, Z, J)` under `hfac`. -/
theorem mean_fac (μ : FinProb Ω) (A : Ω → α) (C : Ω → γ) (L : Ω → Fin 2) (Z : Ω → Fin 3)
    (J : Ω → Fin 2)
    (hfac : ∀ a c l z j, law μ (fun ω => (A ω, C ω, L ω, Z ω, J ω)) (a, c, l, z, j) =
      law μ (fun ω => (A ω, C ω, L ω)) (a, c, l) * WZ l z * WJ l j)
    (g : α → γ → Fin 2 → Fin 3 → Fin 2 → ℝ) :
    ∑ ω, μ.w ω * g (A ω) (C ω) (L ω) (Z ω) (J ω) =
      ∑ ω, μ.w ω * ∑ z, ∑ j, WZ (L ω) z * WJ (L ω) j * g (A ω) (C ω) (L ω) z j := by
  have h1 : ∑ ω, μ.w ω * g (A ω) (C ω) (L ω) (Z ω) (J ω) =
      ∑ t ∈ univ.image A ×ˢ (univ.image C ×ˢ ((univ : Finset (Fin 2)) ×ˢ
          ((univ : Finset (Fin 3)) ×ˢ (univ : Finset (Fin 2))))),
        law μ (fun ω => (A ω, C ω, L ω, Z ω, J ω)) t *
          g t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2 :=
    sum_comp_sub μ (fun ω => (A ω, C ω, L ω, Z ω, J ω))
      (fun t => g t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2) _ (fun ω => by simp)
  have h2 : ∑ ω, μ.w ω * ∑ z, ∑ j, WZ (L ω) z * WJ (L ω) j * g (A ω) (C ω) (L ω) z j =
      ∑ t ∈ univ.image A ×ˢ (univ.image C ×ˢ (univ : Finset (Fin 2))),
        law μ (fun ω => (A ω, C ω, L ω)) t *
          ∑ z, ∑ j, WZ t.2.2 z * WJ t.2.2 j * g t.1 t.2.1 t.2.2 z j :=
    sum_comp_sub μ (fun ω => (A ω, C ω, L ω))
      (fun t => ∑ z, ∑ j, WZ t.2.2 z * WJ t.2.2 j * g t.1 t.2.1 t.2.2 z j) _
      (fun ω => by simp)
  rw [h1, h2]
  simp only [Finset.sum_product, hfac, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ =>
    Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun z _ =>
      Finset.sum_congr rfl fun j _ => ?_
  ring

theorem wJ_point (w : ℝ) (l j : Fin 2) (P : Prop) [Decidable P] :
    w * ∑ x : Fin 3, ∑ i : Fin 2, WZ l x * WJ l i * (if i = j ∧ P then 1 else 0) =
      ∑ k : Fin 2, (if l = k ∧ P then w else 0) * WJ k j := by
  by_cases hP : P
  · simp only [hP, and_true, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, ite_mul, zero_mul, Finset.sum_ite_eq]
    rw [← Finset.sum_mul, WZ_sum, one_mul]
  · simp [hP]

theorem wZ_point (w : ℝ) (l : Fin 2) (z : Fin 3) (P : Prop) [Decidable P] :
    w * ∑ x : Fin 3, ∑ i : Fin 2, WZ l x * WJ l i * (if x = z ∧ P then 1 else 0) =
      ∑ k : Fin 2, (if l = k ∧ P then w else 0) * WZ k z := by
  by_cases hP : P
  · simp only [hP, and_true]
    have hs : ∀ x : Fin 3, ∑ i : Fin 2, WZ l x * WJ l i * (if x = z then 1 else 0) =
        WZ l x * (if x = z then 1 else 0) := by
      intro x
      rw [← Finset.sum_mul, ← Finset.mul_sum, WJ_sum, mul_one]
    simp only [hs]
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      ite_mul, zero_mul, Finset.sum_ite_eq]
  · simp [hP]

/-- The law of `(J, Y)` for `Y` a function of `(A, C)`. -/
theorem law_J {β : Type*} [DecidableEq β] (μ : FinProb Ω) (A : Ω → α) (C : Ω → γ)
    (L : Ω → Fin 2) (Z : Ω → Fin 3) (J : Ω → Fin 2)
    (hfac : ∀ a c l z j, law μ (fun ω => (A ω, C ω, L ω, Z ω, J ω)) (a, c, l, z, j) =
      law μ (fun ω => (A ω, C ω, L ω)) (a, c, l) * WZ l z * WJ l j)
    (φ : α → γ → β) (j : Fin 2) (y : β) :
    law μ (fun ω => (J ω, φ (A ω) (C ω))) (j, y) =
      ∑ l, law μ (fun ω => (L ω, φ (A ω) (C ω))) (l, y) * WJ l j := by
  have h1 : law μ (fun ω => (J ω, φ (A ω) (C ω))) (j, y) =
      ∑ ω, μ.w ω * (if J ω = j ∧ φ (A ω) (C ω) = y then 1 else 0) := by
    unfold law
    refine Finset.sum_congr rfl fun ω _ => ?_
    simp only [Prod.mk.injEq, mul_ite, mul_one, mul_zero]
  refine (h1.trans (mean_fac μ A C L Z J hfac
    (fun a c _ _ j' => if j' = j ∧ φ a c = y then 1 else 0))).trans ?_
  simp only [law, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ => ?_
  simp only [Prod.mk.injEq]
  exact wJ_point (μ.w ω) (L ω) j _

/-- The law of `(Z, Y)` for `Y` a function of `(A, C)`. -/
theorem law_Z {β : Type*} [DecidableEq β] (μ : FinProb Ω) (A : Ω → α) (C : Ω → γ)
    (L : Ω → Fin 2) (Z : Ω → Fin 3) (J : Ω → Fin 2)
    (hfac : ∀ a c l z j, law μ (fun ω => (A ω, C ω, L ω, Z ω, J ω)) (a, c, l, z, j) =
      law μ (fun ω => (A ω, C ω, L ω)) (a, c, l) * WZ l z * WJ l j)
    (φ : α → γ → β) (z : Fin 3) (y : β) :
    law μ (fun ω => (Z ω, φ (A ω) (C ω))) (z, y) =
      ∑ l, law μ (fun ω => (L ω, φ (A ω) (C ω))) (l, y) * WZ l z := by
  have h1 : law μ (fun ω => (Z ω, φ (A ω) (C ω))) (z, y) =
      ∑ ω, μ.w ω * (if Z ω = z ∧ φ (A ω) (C ω) = y then 1 else 0) := by
    unfold law
    refine Finset.sum_congr rfl fun ω _ => ?_
    simp only [Prod.mk.injEq, mul_ite, mul_one, mul_zero]
  refine (h1.trans (mean_fac μ A C L Z J hfac
    (fun a c _ z' _ => if z' = z ∧ φ a c = y then 1 else 0))).trans ?_
  simp only [law, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ => ?_
  simp only [Prod.mk.injEq]
  exact wZ_point (μ.w ω) (L ω) z _

/-- `I(A; B | C) = H(B | C) − H(B | A, C)`. -/
theorem cmi_swap {β : Type*} [DecidableEq β] (μ : FinProb Ω) (A : Ω → α) (B : Ω → β)
    (C : Ω → γ) :
    cmi μ A B C = condEnt μ B C - condEnt μ B (fun ω => (A ω, C ω)) := by
  have h : ent μ (fun ω => (A ω, B ω, C ω)) = ent μ (fun ω => (B ω, A ω, C ω)) :=
    ent_congr μ (fun ω => (A ω, B ω, C ω)) (fun ω => (B ω, A ω, C ω))
      (fun t => (t.2.1, t.1, t.2.2)) (fun t => (t.2.1, t.1, t.2.2)) (fun _ => rfl) (fun _ => rfl)
  simp only [cmi, condEnt, h]
  ring

/-- Values of a finite variable outside its range do not count. -/
theorem sum_image_univ {κ β : Type*} [Fintype κ] [DecidableEq κ] [DecidableEq β]
    (μ : FinProb Ω) (J : Ω → κ) (Y : Ω → β) (y : β) :
    ∑ j ∈ univ.image J, negMulLog (law μ (fun ω => (J ω, Y ω)) (j, y) / law μ Y y) =
      ∑ j, negMulLog (law μ (fun ω => (J ω, Y ω)) (j, y) / law μ Y y) := by
  refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
  have h0 : law μ (fun ω => (J ω, Y ω)) (j, y) = 0 := by
    refine law_eq_zero μ _ fun hm => hj ?_
    obtain ⟨ω, -, hω⟩ := Finset.mem_image.1 hm
    exact Finset.mem_image.2 ⟨ω, Finset.mem_univ _, congrArg Prod.fst hω⟩
  rw [h0, zero_div, negMulLog_zero]

/-- `H(J | Y)` when `J` is `L` through the symmetric channel. -/
theorem condEnt_J {β : Type*} [DecidableEq β] (μ : FinProb Ω) (J L : Ω → Fin 2) (Y : Ω → β)
    (hJ : ∀ j y, law μ (fun ω => (J ω, Y ω)) (j, y) =
      ∑ l, law μ (fun ω => (L ω, Y ω)) (l, y) * WJ l j) :
    condEnt μ J Y = ∑ y ∈ univ.image Y, law μ Y y *
      binEntropy (1/5 + 3/5 * (law μ (fun ω => (L ω, Y ω)) (1, y) / law μ Y y)) := by
  rw [condEnt_eq_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rcases (law_nonneg μ Y y).eq_or_lt with h0 | hp
  · rw [← h0]
    simp
  congr 1
  rw [sum_image_univ μ J Y y, Fin.sum_univ_two, hJ 0 y, hJ 1 y]
  simp only [Fin.sum_univ_two, WJ00, WJ01, WJ10, WJ11]
  have hs := law_two μ L Y y
  generalize law μ Y y = p at hp hs ⊢
  generalize law μ (fun ω => (L ω, Y ω)) (0, y) = q0 at hs ⊢
  generalize law μ (fun ω => (L ω, Y ω)) (1, y) = q1 at hs ⊢
  subst hs
  have hi : (q0 + q1) * (q0 + q1)⁻¹ = 1 := mul_inv_cancel₀ hp.ne'
  have e0 : (q0 * (4/5) + q1 * (1/5)) / (q0 + q1) = 1 - (1/5 + 3/5 * (q1 / (q0 + q1))) := by
    linear_combination (4/5 : ℝ) * hi
  have e1 : (q0 * (1/5) + q1 * (4/5)) / (q0 + q1) = 1/5 + 3/5 * (q1 / (q0 + q1)) := by
    linear_combination (1/5 : ℝ) * hi
  rw [e0, e1, binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  ring

/-- `H(Z | Y)` when `Z` is `L` through the erasure channel. -/
theorem condEnt_Z {β : Type*} [DecidableEq β] (μ : FinProb Ω) (Z : Ω → Fin 3) (L : Ω → Fin 2)
    (Y : Ω → β)
    (hZ : ∀ z y, law μ (fun ω => (Z ω, Y ω)) (z, y) =
      ∑ l, law μ (fun ω => (L ω, Y ω)) (l, y) * WZ l z) :
    condEnt μ Z Y = ∑ y ∈ univ.image Y, law μ Y y *
      (binEntropy (law μ (fun ω => (L ω, Y ω)) (1, y) / law μ Y y) / 2 + log 2) := by
  rw [condEnt_eq_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rcases (law_nonneg μ Y y).eq_or_lt with h0 | hp
  · rw [← h0]
    simp
  congr 1
  rw [sum_image_univ μ Z Y y, Fin.sum_univ_three, hZ 0 y, hZ 1 y, hZ 2 y]
  simp only [Fin.sum_univ_two, WZ00, WZ01, WZ02, WZ10, WZ11, WZ12]
  have hs := law_two μ L Y y
  generalize law μ Y y = p at hp hs ⊢
  generalize law μ (fun ω => (L ω, Y ω)) (0, y) = q0 at hs ⊢
  generalize law μ (fun ω => (L ω, Y ω)) (1, y) = q1 at hs ⊢
  subst hs
  have hi : (q0 + q1) * (q0 + q1)⁻¹ = 1 := mul_inv_cancel₀ hp.ne'
  have e0 : (q0 * (1/2) + q1 * 0) / (q0 + q1) = (1 - q1 / (q0 + q1)) * (1/2) := by
    linear_combination (1/2 : ℝ) * hi
  have e1 : (q0 * 0 + q1 * (1/2)) / (q0 + q1) = q1 / (q0 + q1) * (1/2) := by
    ring
  have e2 : (q0 * (1/2) + q1 * (1/2)) / (q0 + q1) = 1 * (1/2) := by
    linear_combination (1/2 : ℝ) * hi
  have hh : negMulLog (1/2) = log 2 / 2 := by
    show -(1/2 : ℝ) * log (1/2) = log 2 / 2
    rw [one_div, log_inv]
    ring
  rw [e0, e1, e2]
  simp only [negMulLog_mul, negMulLog_one, hh, binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  ring

/-- A sum over the values of `(A, C)`, as a double sum. -/
theorem sum_image_pair (μ : FinProb Ω) (A : Ω → α) (C : Ω → γ) (G : α × γ → ℝ) :
    ∑ y ∈ univ.image (fun ω => (A ω, C ω)), law μ (fun ω => (A ω, C ω)) y * G y =
      ∑ c ∈ univ.image C, ∑ a ∈ univ.image A, law μ (fun ω => (A ω, C ω)) (a, c) * G (a, c) := by
  rw [← sum_comp μ (fun ω => (A ω, C ω)) G,
    sum_comp_sub μ (fun ω => (A ω, C ω)) G (univ.image A ×ˢ univ.image C) (fun ω => by simp),
    Finset.sum_product_right]

/-- `sdpi` for unnormalised weights `p i` and points `q i / p i`. -/
theorem sdpi_unnorm {ι : Type*} (s : Finset ι) (p q : ι → ℝ) (P Q : ℝ)
    (hq0 : ∀ i ∈ s, 0 ≤ q i) (hqp : ∀ i ∈ s, q i ≤ p i)
    (hP : ∑ i ∈ s, p i = P) (hQ : ∑ i ∈ s, q i = Q) :
    P * binEntropy (1/5 + 3/5 * (Q / P)) - ∑ i ∈ s, p i * binEntropy (1/5 + 3/5 * (q i / p i)) ≤
      9/25 * (P * binEntropy (Q / P) - ∑ i ∈ s, p i * binEntropy (q i / p i)) := by
  have hp0 : ∀ i ∈ s, 0 ≤ p i := fun i hi => (hq0 i hi).trans (hqp i hi)
  have hP0 : 0 ≤ P := by
    rw [← hP]
    exact Finset.sum_nonneg hp0
  rcases hP0.eq_or_lt with h0 | hPpos
  · have hz : ∀ i ∈ s, p i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hp0).1 (hP.trans h0.symm)
    have e1 : ∑ i ∈ s, p i * binEntropy (1/5 + 3/5 * (q i / p i)) = 0 :=
      Finset.sum_eq_zero fun i hi => by rw [hz i hi, zero_mul]
    have e2 : ∑ i ∈ s, p i * binEntropy (q i / p i) = 0 :=
      Finset.sum_eq_zero fun i hi => by rw [hz i hi, zero_mul]
    rw [e1, e2, ← h0]
    simp
  · have hw0 : ∀ i ∈ s, 0 ≤ p i / P := fun i hi => div_nonneg (hp0 i hi) hPpos.le
    have hw1 : ∑ i ∈ s, p i / P = 1 := by
      rw [← Finset.sum_div, hP, div_self hPpos.ne']
    have hx : ∀ i ∈ s, q i / p i ∈ Set.Icc (0 : ℝ) 1 := fun i hi =>
      ⟨div_nonneg (hq0 i hi) (hp0 i hi), div_le_one_of_le₀ (hqp i hi) (hp0 i hi)⟩
    have hmean : ∑ i ∈ s, p i / P * (q i / p i) = Q / P := by
      rw [← hQ, Finset.sum_div]
      refine Finset.sum_congr rfl fun i hi => ?_
      rcases (hp0 i hi).eq_or_lt with h | h
      · have hq : q i = 0 := le_antisymm (by rw [h]; exact hqp i hi) (hq0 i hi)
        rw [hq, ← h]
        simp
      · rw [div_mul_div_comm, mul_comm (p i) (q i), mul_div_mul_right _ _ h.ne']
    have key := sdpi s (fun i => p i / P) (fun i => q i / p i) hw0 hw1 hx
    simp only [hmean] at key
    have e1 : ∑ i ∈ s, p i * binEntropy (1/5 + 3/5 * (q i / p i)) =
        P * ∑ i ∈ s, p i / P * binEntropy (1/5 + 3/5 * (q i / p i)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← mul_assoc, mul_div_cancel₀ _ hPpos.ne']
    have e2 : ∑ i ∈ s, p i * binEntropy (q i / p i) =
        P * ∑ i ∈ s, p i / P * binEntropy (q i / p i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← mul_assoc, mul_div_cancel₀ _ hPpos.ne']
    rw [e1, e2, ← mul_sub, ← mul_sub, mul_left_comm]
    exact mul_le_mul_of_nonneg_left key hPpos.le

/-- The final comparison, value by value of `C`. -/
theorem combine {ι κ : Type*} (sC : Finset κ) (sA : Finset ι) (pc qc : κ → ℝ)
    (pac qac : ι → κ → ℝ)
    (hq0 : ∀ c ∈ sC, ∀ a ∈ sA, 0 ≤ qac a c) (hqp : ∀ c ∈ sC, ∀ a ∈ sA, qac a c ≤ pac a c)
    (hP : ∀ c ∈ sC, ∑ a ∈ sA, pac a c = pc c) (hQ : ∀ c ∈ sC, ∑ a ∈ sA, qac a c = qc c)
    (hnn : 0 ≤ ∑ c ∈ sC, pc c * (binEntropy (qc c / pc c) / 2 + log 2) -
      ∑ c ∈ sC, ∑ a ∈ sA, pac a c * (binEntropy (qac a c / pac a c) / 2 + log 2)) :
    ∑ c ∈ sC, pc c * binEntropy (1/5 + 3/5 * (qc c / pc c)) -
        ∑ c ∈ sC, ∑ a ∈ sA, pac a c * binEntropy (1/5 + 3/5 * (qac a c / pac a c)) ≤
      ∑ c ∈ sC, pc c * (binEntropy (qc c / pc c) / 2 + log 2) -
        ∑ c ∈ sC, ∑ a ∈ sA, pac a c * (binEntropy (qac a c / pac a c) / 2 + log 2) := by
  have hR : ∑ c ∈ sC, pc c * (binEntropy (qc c / pc c) / 2 + log 2) -
        ∑ c ∈ sC, ∑ a ∈ sA, pac a c * (binEntropy (qac a c / pac a c) / 2 + log 2) =
      1/2 * ∑ c ∈ sC, (pc c * binEntropy (qc c / pc c) -
        ∑ a ∈ sA, pac a c * binEntropy (qac a c / pac a c)) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c hc => ?_
    have e : ∑ a ∈ sA, pac a c * (binEntropy (qac a c / pac a c) / 2 + log 2) =
        1/2 * ∑ a ∈ sA, pac a c * binEntropy (qac a c / pac a c) +
          (∑ a ∈ sA, pac a c) * log 2 := by
      rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      ring
    rw [e, hP c hc]
    ring
  have hL : ∑ c ∈ sC, pc c * binEntropy (1/5 + 3/5 * (qc c / pc c)) -
        ∑ c ∈ sC, ∑ a ∈ sA, pac a c * binEntropy (1/5 + 3/5 * (qac a c / pac a c)) ≤
      9/25 * ∑ c ∈ sC, (pc c * binEntropy (qc c / pc c) -
        ∑ a ∈ sA, pac a c * binEntropy (qac a c / pac a c)) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun c hc => ?_
    exact sdpi_unnorm sA (fun a => pac a c) (fun a => qac a c) (pc c) (qc c) (hq0 c hc)
      (hqp c hc) (hP c hc) (hQ c hc)
  rw [hR] at hnn ⊢
  linarith

end SingleAux

theorem lessNoisy (μ : FinProb Ω) (A : Ω → α) (C : Ω → γ) (L : Ω → Fin 2) (Z : Ω → Fin 3)
    (J : Ω → Fin 2)
    (hfac : ∀ a c l z j, law μ (fun ω => (A ω, C ω, L ω, Z ω, J ω)) (a, c, l, z, j) =
      law μ (fun ω => (A ω, C ω, L ω)) (a, c, l) * WZ l z * WJ l j) :
    cmi μ A J C ≤ cmi μ A Z C := by
  have hJC : ∀ j c, law μ (fun ω => (J ω, C ω)) (j, c) =
      ∑ l, law μ (fun ω => (L ω, C ω)) (l, c) * WJ l j :=
    fun j c => SingleAux.law_J μ A C L Z J hfac (fun _ c => c) j c
  have hJAC : ∀ j y, law μ (fun ω => (J ω, A ω, C ω)) (j, y) =
      ∑ l, law μ (fun ω => (L ω, A ω, C ω)) (l, y) * WJ l j :=
    fun j y => SingleAux.law_J μ A C L Z J hfac (fun a c => (a, c)) j y
  have hZC : ∀ z c, law μ (fun ω => (Z ω, C ω)) (z, c) =
      ∑ l, law μ (fun ω => (L ω, C ω)) (l, c) * WZ l z :=
    fun z c => SingleAux.law_Z μ A C L Z J hfac (fun _ c => c) z c
  have hZAC : ∀ z y, law μ (fun ω => (Z ω, A ω, C ω)) (z, y) =
      ∑ l, law μ (fun ω => (L ω, A ω, C ω)) (l, y) * WZ l z :=
    fun z y => SingleAux.law_Z μ A C L Z J hfac (fun a c => (a, c)) z y
  have hP : ∀ c ∈ univ.image C,
      ∑ a ∈ univ.image A, law μ (fun ω => (A ω, C ω)) (a, c) = law μ C c :=
    fun c _ => SingleAux.sum_law_out μ A (univ.image A)
      (fun ω => Finset.mem_image_of_mem A (mem_univ ω)) (fun ω => (A ω, C ω))
      (fun a => (a, c)) C c (fun _ _ => Iff.of_eq (Prod.mk.injEq _ _ _ _))
  have hQ : ∀ c ∈ univ.image C, ∑ a ∈ univ.image A,
      law μ (fun ω => (L ω, A ω, C ω)) (1, (a, c)) = law μ (fun ω => (L ω, C ω)) (1, c) :=
    fun c _ => SingleAux.sum_law_out μ A (univ.image A)
      (fun ω => Finset.mem_image_of_mem A (mem_univ ω)) (fun ω => (L ω, A ω, C ω))
      (fun a => (1, (a, c))) (fun ω => (L ω, C ω)) (1, c)
      (fun _ _ => by simp only [Prod.mk.injEq]; exact and_left_comm)
  have hqp : ∀ c ∈ univ.image C, ∀ a ∈ univ.image A,
      law μ (fun ω => (L ω, A ω, C ω)) (1, (a, c)) ≤ law μ (fun ω => (A ω, C ω)) (a, c) := by
    intro c _ a _
    have h : law μ (fun ω => (L ω, A ω, C ω)) (0, (a, c)) +
        law μ (fun ω => (L ω, A ω, C ω)) (1, (a, c)) = law μ (fun ω => (A ω, C ω)) (a, c) :=
      SingleAux.law_two μ L (fun ω => (A ω, C ω)) (a, c)
    have h0 := law_nonneg μ (fun ω => (L ω, A ω, C ω)) (0, (a, c))
    linarith
  have hnn := cmi_nonneg μ A Z C
  rw [SingleAux.cmi_swap μ A Z C, SingleAux.condEnt_Z μ Z L C hZC,
    SingleAux.condEnt_Z μ Z L (fun ω => (A ω, C ω)) hZAC, SingleAux.sum_image_pair μ A C] at hnn
  rw [SingleAux.cmi_swap μ A J C, SingleAux.cmi_swap μ A Z C, SingleAux.condEnt_J μ J L C hJC,
    SingleAux.condEnt_J μ J L (fun ω => (A ω, C ω)) hJAC, SingleAux.condEnt_Z μ Z L C hZC,
    SingleAux.condEnt_Z μ Z L (fun ω => (A ω, C ω)) hZAC, SingleAux.sum_image_pair μ A C,
    SingleAux.sum_image_pair μ A C]
  exact SingleAux.combine (univ.image C) (univ.image A) (fun c => law μ C c)
    (fun c => law μ (fun ω => (L ω, C ω)) (1, c))
    (fun a c => law μ (fun ω => (A ω, C ω)) (a, c))
    (fun a c => law μ (fun ω => (L ω, A ω, C ω)) (1, (a, c))) (fun _ _ _ _ => law_nonneg _ _ _)
    hqp hP hQ hnn

end E18
