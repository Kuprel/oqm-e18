module

public import E18.FormFin

/-!
# Intrinsic information is superadditive over independent samples

For `N` independent samples of `(X, Y, Z)` and the output `c` of any channel from the samples of
`Z` to a finite set, `I(Xᴺ; Yᴺ | c) ≥ N · I(X;Y↓Z)` (`cmi_ideal_ge`). By the chain rule,
`I(Xᴺ; Yᴺ | c)` is at least the sum over `i` of `I(Xᵢ; Yᵢ | c, X_{<i}, Y_{<i})`, and given `Zᵢ` the
variables `(c, X_{<i}, Y_{<i})` are independent of `(Xᵢ, Yᵢ)`: they are the output of a channel
from `Zᵢ`, so each term is at least the intrinsic information.

The proof is by induction on `N`, splitting off the first sample (`join`). With `X₀, Y₀` the first
samples and `X', Y'` the others, `I(X₀X'; Y₀Y' | c) ≥ I(X'; Y' | c) + I(X₀; Y₀ | X', Y', c)`
(`cmi_split_ge`). The first term is a conditional mutual information for `N` samples and the
channel `wTail` that draws the first sample of `Z` from its law (`law_tail`, `cmi_push`); the
second is at least `I(X;Y↓Z)`, because `(X', Y', c)` is the output of a channel from `Z₀`
(`law_head`, `intrinsicInfo_le_cmi`).
-/

open Real

@[expose] public noncomputable section
namespace E18

namespace FormSuperAux

variable {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω']
variable {α β γ δ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq δ]

/-! ### Laws -/

/-- The law of a variable with values in a finite type adds up to one. -/
theorem sum_law_univ [Fintype α] (μ : FinProb Ω) (X : Ω → α) : ∑ a, law μ X a = 1 := by
  rw [← sum_law μ X]
  exact (Finset.sum_subset (Finset.subset_univ _) (fun a _ ha => law_eq_zero μ X ha)).symm

/-- `sum_comp`, summed over all the values of a finite type. -/
theorem sum_comp_univ [Fintype α] (μ : FinProb Ω) (X : Ω → α) (f : α → ℝ) :
    ∑ ω, μ.w ω * f (X ω) = ∑ a, law μ X a * f a := by
  rw [sum_comp μ X f]
  exact Finset.sum_subset (Finset.subset_univ _)
    (fun a _ ha => by rw [law_eq_zero μ X ha, zero_mul])

/-- Summing out the first component of a law. -/
theorem law_sum_fst [Fintype α] (μ : FinProb Ω) (X : Ω → α) (Z : Ω → γ) (c : γ) :
    ∑ a, law μ (fun ω => (X ω, Z ω)) (a, c) = law μ Z c := by
  unfold law
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun ω _ => ?_)
  by_cases hZ : Z ω = c
  · simp [hZ]
  · simp [hZ]

/-- Summing out the middle component of a law. -/
theorem law_sum_mid [Fintype β] (μ : FinProb Ω) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) (a : α)
    (c : γ) :
    ∑ b, law μ (fun ω => (X ω, Y ω, Z ω)) (a, b, c) = law μ (fun ω => (X ω, Z ω)) (a, c) := by
  unfold law
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun ω _ => ?_)
  by_cases hX : X ω = a
  · by_cases hZ : Z ω = c
    · simp [hX, hZ]
    · simp [hZ]
  · simp [hX]

/-! ### Only the law matters -/

/-- Means of functions of `φ` under `μ` are means under `ν`, if `ν` is the law of `φ`. -/
theorem sum_push [DecidableEq Ω'] (μ : FinProb Ω) (ν : FinProb Ω') (φ : Ω → Ω')
    (hφ : ∀ ω', law μ φ ω' = ν.w ω') (g : Ω' → ℝ) :
    ∑ ω, μ.w ω * g (φ ω) = ∑ ω', ν.w ω' * g ω' := by
  rw [sum_comp_univ μ φ g]
  exact Finset.sum_congr rfl (fun ω' _ => by rw [hφ])

/-- Laws of functions of `φ` under `μ` are laws under `ν`, if `ν` is the law of `φ`. -/
theorem law_push [DecidableEq Ω'] (μ : FinProb Ω) (ν : FinProb Ω') (φ : Ω → Ω')
    (hφ : ∀ ω', law μ φ ω' = ν.w ω') (X : Ω' → α) (a : α) :
    law μ (fun ω => X (φ ω)) a = law ν X a := by
  have h := sum_push μ ν φ hφ (fun ω' => if X ω' = a then 1 else 0)
  simp only [mul_ite, mul_one, mul_zero] at h
  exact h

/-- Entropies of functions of `φ` under `μ` are entropies under `ν`, if `ν` is the law of `φ`. -/
theorem ent_push [DecidableEq Ω'] (μ : FinProb Ω) (ν : FinProb Ω') (φ : Ω → Ω')
    (hφ : ∀ ω', law μ φ ω' = ν.w ω') (X : Ω' → α) :
    ent μ (fun ω => X (φ ω)) = ent ν X := by
  have h2 : ∑ ω, μ.w ω * log (law ν X (X (φ ω))) = ∑ ω', ν.w ω' * log (law ν X (X ω')) :=
    sum_push μ ν φ hφ (fun ω' => log (law ν X (X ω')))
  rw [ent_eq_pointwise, ent_eq_pointwise, ← h2]
  simp only [law_push μ ν φ hφ X]

/-- Conditional mutual information only depends on the law: if `ν` is the law of `φ`, then
variables of `φ` have under `μ` the conditional mutual information they have under `ν`. -/
theorem cmi_push [DecidableEq Ω'] (μ : FinProb Ω) (ν : FinProb Ω') (φ : Ω → Ω')
    (hφ : ∀ ω', law μ φ ω' = ν.w ω') (X : Ω' → α) (Y : Ω' → β) (Z : Ω' → γ) :
    cmi μ (fun ω => X (φ ω)) (fun ω => Y (φ ω)) (fun ω => Z (φ ω)) = cmi ν X Y Z := by
  have h1 : ent μ (fun ω => (X (φ ω), Z (φ ω))) = ent ν (fun ω' => (X ω', Z ω')) :=
    ent_push μ ν φ hφ (fun ω' => (X ω', Z ω'))
  have h2 : ent μ (fun ω => Z (φ ω)) = ent ν Z := ent_push μ ν φ hφ Z
  have h3 : ent μ (fun ω => (X (φ ω), Y (φ ω), Z (φ ω))) =
      ent ν (fun ω' => (X ω', Y ω', Z ω')) :=
    ent_push μ ν φ hφ (fun ω' => (X ω', Y ω', Z ω'))
  have h4 : ent μ (fun ω => (Y (φ ω), Z (φ ω))) = ent ν (fun ω' => (Y ω', Z ω')) :=
    ent_push μ ν φ hφ (fun ω' => (Y ω', Z ω'))
  simp only [cmi, condEnt]
  rw [h1, h2, h3, h4]

/-! ### Symmetry and the chain rule -/

/-- `I(X;Y|Z) = I(Y;X|Z)`. -/
theorem cmi_comm (μ : FinProb Ω) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    cmi μ X Y Z = cmi μ Y X Z := by
  have h : ent μ (fun ω => (X ω, Y ω, Z ω)) = ent μ (fun ω => (Y ω, X ω, Z ω)) :=
    ent_congr μ _ _ (fun p : α × β × γ => (p.2.1, p.1, p.2.2))
      (fun p : β × α × γ => (p.2.1, p.1, p.2.2)) (fun _ => rfl) (fun _ => rfl)
  simp only [cmi, condEnt]
  linarith

/-- Relabelling the first variable of a conditional mutual information. -/
theorem cmi_congr_left (μ : FinProb Ω) (X : Ω → α) (X' : Ω → δ) (Y : Ω → β) (Z : Ω → γ)
    (f : α → δ) (g : δ → α) (hf : ∀ ω, X' ω = f (X ω)) (hg : ∀ ω, X ω = g (X' ω)) :
    cmi μ X Y Z = cmi μ X' Y Z := by
  rw [cmi_comm μ X Y Z, cmi_comm μ X' Y Z]
  exact cmi_congr_mid μ Y X X' Z f g hf hg

/-- `I(X₀X'; Y₀Y' | C) ≥ I(X'; Y' | C) + I(X₀; Y₀ | X', Y', C)`. -/
theorem cmi_split_ge {α' β' : Type*} [DecidableEq α'] [DecidableEq β'] (μ : FinProb Ω)
    (X0 : Ω → α) (X' : Ω → α') (Y0 : Ω → β) (Y' : Ω → β') (C : Ω → γ) :
    cmi μ X' Y' C + cmi μ X0 Y0 (fun ω => (X' ω, Y' ω, C ω)) ≤
      cmi μ (fun ω => (X0 ω, X' ω)) (fun ω => (Y0 ω, Y' ω)) C := by
  have e1 : cmi μ (fun ω => (X0 ω, X' ω)) (fun ω => (Y0 ω, Y' ω)) C =
      cmi μ (fun ω => (X0 ω, X' ω)) Y' C +
        cmi μ (fun ω => (X0 ω, X' ω)) Y0 (fun ω => (Y' ω, C ω)) :=
    cmi_pair μ (fun ω => (X0 ω, X' ω)) Y0 Y' C
  have e2 : cmi μ (fun ω => (X0 ω, X' ω)) Y' C = cmi μ Y' (fun ω => (X0 ω, X' ω)) C :=
    cmi_comm μ _ _ _
  have e3 : cmi μ Y' (fun ω => (X0 ω, X' ω)) C =
      cmi μ Y' X' C + cmi μ Y' X0 (fun ω => (X' ω, C ω)) :=
    cmi_pair μ Y' X0 X' C
  have e4 : cmi μ Y' X' C = cmi μ X' Y' C := cmi_comm μ _ _ _
  have e5 : cmi μ (fun ω => (X0 ω, X' ω)) Y0 (fun ω => (Y' ω, C ω)) =
      cmi μ Y0 (fun ω => (X0 ω, X' ω)) (fun ω => (Y' ω, C ω)) :=
    cmi_comm μ _ _ _
  have e6 : cmi μ Y0 (fun ω => (X0 ω, X' ω)) (fun ω => (Y' ω, C ω)) =
      cmi μ Y0 X' (fun ω => (Y' ω, C ω)) + cmi μ Y0 X0 (fun ω => (X' ω, Y' ω, C ω)) :=
    cmi_pair μ Y0 X0 X' (fun ω => (Y' ω, C ω))
  have e7 : cmi μ Y0 X0 (fun ω => (X' ω, Y' ω, C ω)) =
      cmi μ X0 Y0 (fun ω => (X' ω, Y' ω, C ω)) := cmi_comm μ _ _ _
  have n1 := cmi_nonneg μ Y' X0 (fun ω => (X' ω, C ω))
  have n2 := cmi_nonneg μ Y0 X' (fun ω => (Y' ω, C ω))
  linarith

/-! ### `condMutualInfo` and `cmi` -/

/-- `I(X;Y|Z)` is the mean of `log (p(x,y,z) p(z) / (p(x,z) p(y,z)))`. -/
theorem cmi_eq_pointwise (μ : FinProb Ω) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    cmi μ X Y Z = ∑ ω, μ.w ω * log (law μ (fun ω => (X ω, Y ω, Z ω)) (X ω, Y ω, Z ω) *
      law μ Z (Z ω) / (law μ (fun ω => (X ω, Z ω)) (X ω, Z ω) *
        law μ (fun ω => (Y ω, Z ω)) (Y ω, Z ω))) := by
  have hs : ∑ ω, μ.w ω * log (law μ (fun ω => (X ω, Y ω, Z ω)) (X ω, Y ω, Z ω) *
      law μ Z (Z ω) / (law μ (fun ω => (X ω, Z ω)) (X ω, Z ω) *
        law μ (fun ω => (Y ω, Z ω)) (Y ω, Z ω))) =
      ∑ ω, μ.w ω * log (law μ (fun ω => (X ω, Y ω, Z ω)) (X ω, Y ω, Z ω)) +
        ∑ ω, μ.w ω * log (law μ Z (Z ω)) -
        ∑ ω, μ.w ω * log (law μ (fun ω => (X ω, Z ω)) (X ω, Z ω)) -
        ∑ ω, μ.w ω * log (law μ (fun ω => (Y ω, Z ω)) (Y ω, Z ω)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun ω _ => ?_)
    rcases (μ.nonneg ω).eq_or_lt with h0 | hpos
    · rw [← h0]
      ring
    · have a1 : 0 < law μ (fun ω => (X ω, Y ω, Z ω)) (X ω, Y ω, Z ω) :=
        law_pos μ (fun ω => (X ω, Y ω, Z ω)) hpos
      have a2 : 0 < law μ Z (Z ω) := law_pos μ Z hpos
      have a3 : 0 < law μ (fun ω => (X ω, Z ω)) (X ω, Z ω) :=
        law_pos μ (fun ω => (X ω, Z ω)) hpos
      have a4 : 0 < law μ (fun ω => (Y ω, Z ω)) (Y ω, Z ω) :=
        law_pos μ (fun ω => (Y ω, Z ω)) hpos
      rw [Real.log_div (mul_pos a1 a2).ne' (mul_pos a3 a4).ne', Real.log_mul a1.ne' a2.ne',
        Real.log_mul a3.ne' a4.ne']
      ring
  have e1 : ent μ (fun ω => (X ω, Z ω)) =
      -∑ ω, μ.w ω * log (law μ (fun ω => (X ω, Z ω)) (X ω, Z ω)) := ent_eq_pointwise μ _
  have e2 : ent μ Z = -∑ ω, μ.w ω * log (law μ Z (Z ω)) := ent_eq_pointwise μ Z
  have e3 : ent μ (fun ω => (X ω, Y ω, Z ω)) =
      -∑ ω, μ.w ω * log (law μ (fun ω => (X ω, Y ω, Z ω)) (X ω, Y ω, Z ω)) :=
    ent_eq_pointwise μ _
  have e4 : ent μ (fun ω => (Y ω, Z ω)) =
      -∑ ω, μ.w ω * log (law μ (fun ω => (Y ω, Z ω)) (Y ω, Z ω)) := ent_eq_pointwise μ _
  rw [hs]
  simp only [cmi, condEnt]
  linarith

/-- `condMutualInfo` of the law of `(X, Y, V)` is `I(X;Y|V)`. -/
theorem cmi_eq_condMutualInfo {x y k : ℕ} (μ : FinProb Ω) (X : Ω → Fin x) (Y : Ω → Fin y)
    (V : Ω → Fin k) :
    cmi μ X Y V = condMutualInfo (fun s t w => law μ (fun ω => (X ω, Y ω, V ω)) (s, t, w)) := by
  have m1 : ∀ s w, ∑ t', law μ (fun ω => (X ω, Y ω, V ω)) (s, t', w) =
      law μ (fun ω => (X ω, V ω)) (s, w) := fun s w => law_sum_mid μ X Y V s w
  have m2 : ∀ t w, ∑ s', law μ (fun ω => (X ω, Y ω, V ω)) (s', t, w) =
      law μ (fun ω => (Y ω, V ω)) (t, w) :=
    fun t w => law_sum_fst μ X (fun ω => (Y ω, V ω)) (t, w)
  have m3 : ∀ w, ∑ s', law μ (fun ω => (X ω, V ω)) (s', w) = law μ V w :=
    fun w => law_sum_fst μ X V w
  rw [cmi_eq_pointwise, sum_comp_univ μ (fun ω => (X ω, Y ω, V ω))
    (fun p => log (law μ (fun ω => (X ω, Y ω, V ω)) p * law μ V p.2.2 /
      (law μ (fun ω => (X ω, V ω)) (p.1, p.2.2) * law μ (fun ω => (Y ω, V ω)) (p.2.1, p.2.2))))]
  simp only [condMutualInfo, m1, m2, m3, Fintype.sum_prod_type]

/-- The bridge to `intrinsicInfo`: if `(X, Y, V)` has the law of `(X, Y)` together with the
output of a channel `K` from `Z`, then `I(X;Y↓Z) ≤ I(X;Y|V)`. -/
theorem intrinsicInfo_le_cmi {x y z : ℕ} (P : Fin x → Fin y → Fin z → ℝ) [Fintype γ]
    (μ : FinProb Ω) (X : Ω → Fin x) (Y : Ω → Fin y) (V : Ω → γ) (K : Fin z → γ → ℝ)
    (hK0 : ∀ e v, 0 ≤ K e v) (hK1 : ∀ e, ∑ v, K e v = 1)
    (h : ∀ s t v, law μ (fun ω => (X ω, Y ω, V ω)) (s, t, v) = ∑ e, P s t e * K e v) :
    intrinsicInfo P ≤ cmi μ X Y V := by
  have hcmi : cmi μ X Y V = condMutualInfo
      (fun s t w => ∑ e, P s t e * K e ((Fintype.equivFin γ).symm w)) := by
    rw [cmi_congr_right μ X Y V (fun ω => Fintype.equivFin γ (V ω)) (Fintype.equivFin γ)
        (Fintype.equivFin γ).symm (fun _ => rfl)
        (fun ω => ((Fintype.equivFin γ).symm_apply_apply (V ω)).symm),
      cmi_eq_condMutualInfo]
    congr 1
    funext s t w
    rw [← h]
    unfold law
    refine Finset.sum_congr rfl (fun ω _ => ?_)
    simp only [Prod.mk.injEq, Equiv.eq_symm_apply]
  by_cases hb : BddBelow (Set.range fun C : Channel z =>
      condMutualInfo fun s t w => ∑ e, P s t e * C.2.1 e w)
  · rw [hcmi]
    exact ciInf_le hb ⟨Fintype.card γ, fun e w => K e ((Fintype.equivFin γ).symm w),
      fun _ _ => hK0 _ _,
      fun e => (Equiv.sum_comp (Fintype.equivFin γ).symm (K e)).trans (hK1 e)⟩
  · rw [intrinsicInfo, Real.iInf_of_not_bddBelow hb]
    exact cmi_nonneg μ X Y V

/-! ### Splitting off the first sample -/

/-- Collapsing a sum against the indicator of `s = a ∧ t = b`. -/
theorem sum_ite_pair {A A' M : Type*} [Fintype A] [Fintype A'] [Fintype M] [DecidableEq A]
    [DecidableEq A'] (a : A) (b : A') (p : M → Prop) [DecidablePred p] (G : A → A' → M → ℝ) :
    ∑ s, ∑ t, ∑ m, (if s = a ∧ t = b ∧ p m then G s t m else 0) =
      ∑ m, if p m then G a b m else 0 := by
  rw [Finset.sum_eq_single a, Finset.sum_eq_single b]
  · simp
  · intro t _ ht
    simp [ht]
  · simp
  · intro s _ hs
    simp [hs]
  · simp

/-- The first sample `q = (e₀, s₀, t₀)` of `(Z, X, Y)`, put in front of `N` more samples and a
channel output. -/
def join {x y z N : ℕ} {B : Type*} (q : Fin z × Fin x × Fin y)
    (ω : (Fin N → Fin x) × (Fin N → Fin y) × (Fin N → Fin z) × B) :
    (Fin (N + 1) → Fin x) × (Fin (N + 1) → Fin y) × (Fin (N + 1) → Fin z) × B :=
  (Fin.cons q.2.1 ω.1, Fin.cons q.2.2 ω.2.1, Fin.cons q.1 ω.2.2.1, ω.2.2.2)

/-- A sum over `N + 1` samples and a channel output, with the first sample split off. -/
theorem sum_join {x y z N : ℕ} {B : Type*} [Fintype B]
    (F : (Fin (N + 1) → Fin x) × (Fin (N + 1) → Fin y) × (Fin (N + 1) → Fin z) × B → ℝ) :
    ∑ v, F v = ∑ q : Fin z × Fin x × Fin y, ∑ ω, F (join q ω) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv
    { toFun := fun p => join p.1 p.2
      invFun := fun v => ((v.2.2.1 0, v.1 0, v.2.1 0),
        (Fin.tail v.1, Fin.tail v.2.1, Fin.tail v.2.2.1, v.2.2.2))
      left_inv := fun p => by simp [join]
      right_inv := fun v => by simp [join] } _ _ (fun _ => rfl)).symm

theorem idealProb_w {x y z : ℕ} (P : Fin x → Fin y → Fin z → ℝ) (hP0 : ∀ s t e, 0 ≤ P s t e)
    (hP1 : ∑ s, ∑ t, ∑ e, P s t e = 1) (N : ℕ) {B : Type*} [Fintype B]
    (W : (Fin N → Fin z) → B → ℝ) (hW0 : ∀ e c, 0 ≤ W e c) (hW1 : ∀ e, ∑ c, W e c = 1)
    (v : (Fin N → Fin x) × (Fin N → Fin y) × (Fin N → Fin z) × B) :
    (idealProb P hP0 hP1 N W hW0 hW1).w v =
      (∏ r, P (v.1 r) (v.2.1 r) (v.2.2.1 r)) * W v.2.2.1 v.2.2.2 :=
  rfl

theorem w_join {x y z N : ℕ} (P : Fin x → Fin y → Fin z → ℝ) (hP0 : ∀ s t e, 0 ≤ P s t e)
    (hP1 : ∑ s, ∑ t, ∑ e, P s t e = 1) {B : Type*} [Fintype B]
    (W : (Fin (N + 1) → Fin z) → B → ℝ) (hW0 : ∀ e c, 0 ≤ W e c) (hW1 : ∀ e, ∑ c, W e c = 1)
    (q : Fin z × Fin x × Fin y) (ω : (Fin N → Fin x) × (Fin N → Fin y) × (Fin N → Fin z) × B) :
    (idealProb P hP0 hP1 (N + 1) W hW0 hW1).w (join q ω) =
      P q.2.1 q.2.2 q.1 *
        ((∏ r, P (ω.1 r) (ω.2.1 r) (ω.2.2.1 r)) * W (Fin.cons q.1 ω.2.2.1) ω.2.2.2) := by
  rw [idealProb_w, Fin.prod_univ_succ]
  simp only [join, Fin.cons_zero, Fin.cons_succ]
  ring

/-- The law of `Z`. -/
def pz {x y z : ℕ} (P : Fin x → Fin y → Fin z → ℝ) (e : Fin z) : ℝ :=
  ∑ s, ∑ t, P s t e

theorem pz_nonneg {x y z : ℕ} (P : Fin x → Fin y → Fin z → ℝ) (hP0 : ∀ s t e, 0 ≤ P s t e)
    (e : Fin z) : 0 ≤ pz P e :=
  Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun t _ => hP0 s t e

theorem sum_pz {x y z : ℕ} (P : Fin x → Fin y → Fin z → ℝ)
    (hP1 : ∑ s, ∑ t, ∑ e, P s t e = 1) : ∑ e, pz P e = 1 :=
  calc ∑ e, pz P e = ∑ s, ∑ e, ∑ t, P s t e := Finset.sum_comm
    _ = ∑ s, ∑ t, ∑ e, P s t e := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = 1 := hP1

/-- The channel from the last `N` samples of `Z`, with the first sample of `Z` drawn from its
law. -/
def wTail {x y z N : ℕ} (P : Fin x → Fin y → Fin z → ℝ) {B : Type*}
    (W : (Fin (N + 1) → Fin z) → B → ℝ) (e : Fin N → Fin z) (c : B) : ℝ :=
  ∑ e0, pz P e0 * W (Fin.cons e0 e) c

theorem wTail_nonneg {x y z N : ℕ} (P : Fin x → Fin y → Fin z → ℝ) (hP0 : ∀ s t e, 0 ≤ P s t e)
    {B : Type*} (W : (Fin (N + 1) → Fin z) → B → ℝ) (hW0 : ∀ e c, 0 ≤ W e c)
    (e : Fin N → Fin z) (c : B) : 0 ≤ wTail P W e c :=
  Finset.sum_nonneg fun e0 _ => mul_nonneg (pz_nonneg P hP0 e0) (hW0 _ _)

theorem sum_wTail {x y z N : ℕ} (P : Fin x → Fin y → Fin z → ℝ)
    (hP1 : ∑ s, ∑ t, ∑ e, P s t e = 1) {B : Type*} [Fintype B]
    (W : (Fin (N + 1) → Fin z) → B → ℝ) (hW1 : ∀ e, ∑ c, W e c = 1) (e : Fin N → Fin z) :
    ∑ c, wTail P W e c = 1 := by
  unfold wTail
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, hW1, mul_one]
  exact sum_pz P hP1

/-- The last `N` samples and the channel output have the law of `N` samples and the output of
`wTail`. -/
theorem law_tail {x y z N : ℕ} (P : Fin x → Fin y → Fin z → ℝ) (hP0 : ∀ s t e, 0 ≤ P s t e)
    (hP1 : ∑ s, ∑ t, ∑ e, P s t e = 1) {B : Type*} [Fintype B] [DecidableEq B]
    (W : (Fin (N + 1) → Fin z) → B → ℝ) (hW0 : ∀ e c, 0 ≤ W e c) (hW1 : ∀ e, ∑ c, W e c = 1)
    (hT0 : ∀ e c, 0 ≤ wTail P W e c) (hT1 : ∀ e, ∑ c, wTail P W e c = 1)
    (ω' : (Fin N → Fin x) × (Fin N → Fin y) × (Fin N → Fin z) × B) :
    law (idealProb P hP0 hP1 (N + 1) W hW0 hW1)
        (fun v => (Fin.tail v.1, Fin.tail v.2.1, Fin.tail v.2.2.1, v.2.2.2)) ω' =
      (idealProb P hP0 hP1 N (wTail P W) hT0 hT1).w ω' := by
  unfold law
  rw [sum_join]
  simp only [w_join]
  simp only [join, Fin.tail_cons, Prod.mk.eta, Fintype.sum_ite_eq']
  rw [idealProb_w, wTail, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e0 _ => ?_
  rw [Fintype.sum_prod_type]
  simp only [pz, ← Finset.sum_mul]
  ring

/-- Given the first sample of `Z`, the first samples of `X` and `Y` are independent of the other
samples and the channel output: these are the output of a channel from the first sample of `Z`. -/
theorem law_head {x y z N : ℕ} (P : Fin x → Fin y → Fin z → ℝ) (hP0 : ∀ s t e, 0 ≤ P s t e)
    (hP1 : ∑ s, ∑ t, ∑ e, P s t e = 1) {B : Type*} [Fintype B] [DecidableEq B]
    (W : (Fin (N + 1) → Fin z) → B → ℝ) (hW0 : ∀ e c, 0 ≤ W e c) (hW1 : ∀ e, ∑ c, W e c = 1)
    (a : Fin x) (b : Fin y) (u : (Fin N → Fin x) × (Fin N → Fin y) × B) :
    law (idealProb P hP0 hP1 (N + 1) W hW0 hW1)
        (fun v => (v.1 0, v.2.1 0, (Fin.tail v.1, Fin.tail v.2.1, v.2.2.2))) (a, b, u) =
      ∑ e0, P a b e0 * law (idealProb P hP0 hP1 N (fun e c => W (Fin.cons e0 e) c)
        (fun _ _ => hW0 _ _) (fun _ => hW1 _)) (fun ω => (ω.1, ω.2.1, ω.2.2.2)) u := by
  unfold law
  rw [sum_join, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun e0 _ => ?_
  rw [Fintype.sum_prod_type]
  simp only [w_join]
  simp only [join, Fin.cons_zero, Fin.tail_cons, Prod.mk.injEq]
  rw [sum_ite_pair a b
    (fun ω : (Fin N → Fin x) × (Fin N → Fin y) × (Fin N → Fin z) × B =>
      (ω.1, ω.2.1, ω.2.2.2) = u), Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω _ => ?_
  simp only [idealProb_w, mul_ite, mul_zero]

end FormSuperAux

open FormSuperAux in
/-- `N · I(X;Y↓Z) ≤ I(Xᴺ; Yᴺ | c)` for `N` samples and a channel `W` from the samples of `Z`. -/
theorem cmi_ideal_ge {x y z : ℕ} (P : Fin x → Fin y → Fin z → ℝ) (hP0 : ∀ s t e, 0 ≤ P s t e)
    (hP1 : ∑ s, ∑ t, ∑ e, P s t e = 1) (N : ℕ) {β : Type*} [Fintype β] [DecidableEq β]
    (W : (Fin N → Fin z) → β → ℝ) (hW0 : ∀ e c, 0 ≤ W e c) (hW1 : ∀ e, ∑ c, W e c = 1) :
    (N : ℝ) * intrinsicInfo P ≤
      cmi (idealProb P hP0 hP1 N W hW0 hW1) (fun v => v.1) (fun v => v.2.1) (fun v => v.2.2.2) := by
  induction N generalizing β with
  | zero =>
    rw [Nat.cast_zero, zero_mul]
    exact cmi_nonneg _ _ _ _
  | succ N ih =>
    have hT0 : ∀ e c, 0 ≤ wTail P W e c := wTail_nonneg P hP0 W hW0
    have hT1 : ∀ e, ∑ c, wTail P W e c = 1 := sum_wTail P hP1 W hW1
    have h1 : (N : ℝ) * intrinsicInfo P ≤ cmi (idealProb P hP0 hP1 N (wTail P W) hT0 hT1)
        (fun v => v.1) (fun v => v.2.1) (fun v => v.2.2.2) := ih (wTail P W) hT0 hT1
    have hsplit : cmi (idealProb P hP0 hP1 (N + 1) W hW0 hW1) (fun v => Fin.tail v.1)
          (fun v => Fin.tail v.2.1) (fun v => v.2.2.2) +
        cmi (idealProb P hP0 hP1 (N + 1) W hW0 hW1) (fun v => v.1 0) (fun v => v.2.1 0)
          (fun v => (Fin.tail v.1, Fin.tail v.2.1, v.2.2.2)) ≤
        cmi (idealProb P hP0 hP1 (N + 1) W hW0 hW1) (fun v => (v.1 0, Fin.tail v.1))
          (fun v => (v.2.1 0, Fin.tail v.2.1)) (fun v => v.2.2.2) :=
      cmi_split_ge (idealProb P hP0 hP1 (N + 1) W hW0 hW1)
        (fun v => v.1 0) (fun v => Fin.tail v.1) (fun v => v.2.1 0) (fun v => Fin.tail v.2.1)
        (fun v => v.2.2.2)
    have hc1 : cmi (idealProb P hP0 hP1 (N + 1) W hW0 hW1) (fun v => v.1) (fun v => v.2.1)
          (fun v => v.2.2.2) =
        cmi (idealProb P hP0 hP1 (N + 1) W hW0 hW1) (fun v => (v.1 0, Fin.tail v.1))
          (fun v => (v.2.1 0, Fin.tail v.2.1)) (fun v => v.2.2.2) :=
      (cmi_congr_left (idealProb P hP0 hP1 (N + 1) W hW0 hW1) (fun v => v.1)
          (fun v => (v.1 0, Fin.tail v.1)) (fun v => v.2.1) (fun v => v.2.2.2)
          (fun s => (s 0, Fin.tail s)) (fun p => (Fin.cons p.1 p.2 : Fin (N + 1) → Fin x))
          (fun _ => rfl) (fun v => (Fin.cons_self_tail v.1).symm)).trans
        (cmi_congr_mid (idealProb P hP0 hP1 (N + 1) W hW0 hW1)
          (fun v => (v.1 0, Fin.tail v.1)) (fun v => v.2.1) (fun v => (v.2.1 0, Fin.tail v.2.1))
          (fun v => v.2.2.2)
          (fun t => (t 0, Fin.tail t)) (fun p => (Fin.cons p.1 p.2 : Fin (N + 1) → Fin y))
          (fun _ => rfl) (fun v => (Fin.cons_self_tail v.2.1).symm))
    have hpush : cmi (idealProb P hP0 hP1 (N + 1) W hW0 hW1) (fun v => Fin.tail v.1)
          (fun v => Fin.tail v.2.1) (fun v => v.2.2.2) =
        cmi (idealProb P hP0 hP1 N (wTail P W) hT0 hT1) (fun v => v.1) (fun v => v.2.1)
          (fun v => v.2.2.2) :=
      cmi_push (idealProb P hP0 hP1 (N + 1) W hW0 hW1)
        (idealProb P hP0 hP1 N (wTail P W) hT0 hT1)
        (fun v => (Fin.tail v.1, Fin.tail v.2.1, Fin.tail v.2.2.1, v.2.2.2))
        (law_tail P hP0 hP1 W hW0 hW1 hT0 hT1) (fun v => v.1) (fun v => v.2.1)
        (fun v => v.2.2.2)
    have hbridge : intrinsicInfo P ≤ cmi (idealProb P hP0 hP1 (N + 1) W hW0 hW1)
        (fun v => v.1 0) (fun v => v.2.1 0) (fun v => (Fin.tail v.1, Fin.tail v.2.1, v.2.2.2)) :=
      intrinsicInfo_le_cmi P (idealProb P hP0 hP1 (N + 1) W hW0 hW1)
        (fun v => v.1 0) (fun v => v.2.1 0) (fun v => (Fin.tail v.1, Fin.tail v.2.1, v.2.2.2))
        (fun e0 u => law (idealProb P hP0 hP1 N (fun e c => W (Fin.cons e0 e) c)
          (fun _ _ => hW0 _ _) (fun _ => hW1 _)) (fun ω => (ω.1, ω.2.1, ω.2.2.2)) u)
        (fun _ _ => law_nonneg _ _ _) (fun _ => sum_law_univ _ _)
        (law_head P hP0 hP1 W hW0 hW1)
    rw [Nat.cast_succ, add_mul, one_mul]
    linarith

end E18
