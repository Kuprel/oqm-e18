module

public import Mathlib

/-!
# Shannon entropy on a finite probability space

A finite probability space is a finite type `Ω` with nonnegative weights that add up to one. Random
variables are functions on `Ω` with values in any type with decidable equality; laws and entropies
only look at the finitely many values a variable takes. Entropies are in nats.

`condEnt μ X Y = H(X,Y) − H(Y)` and `cmi μ X Y Z = H(X|Z) − H(X|Y,Z)`. Most proofs go through the
pointwise form `ent_eq_pointwise`: `H(X)` is the mean of `−log p(X)`. The main inequality is
`cmi_nonneg` (strong subadditivity): Gibbs' inequality (`gibbs`) for the law of `(X, Y, Z)` against
`p(x,z) p(y,z) / p(z)`.
-/

open Real Finset

@[expose] public noncomputable section
namespace E18

/-- A finite probability space. -/
structure FinProb (Ω : Type*) [Fintype Ω] where
  w : Ω → ℝ
  nonneg : ∀ ω, 0 ≤ w ω
  sum_one : ∑ ω, w ω = 1

variable {Ω : Type*} [Fintype Ω]
variable {α β γ δ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq δ]

/-- The law of a random variable. -/
def law (μ : FinProb Ω) (X : Ω → α) (a : α) : ℝ :=
  ∑ ω, if X ω = a then μ.w ω else 0

/-- Shannon entropy in nats; the sum runs over the values `X` takes. -/
def ent (μ : FinProb Ω) (X : Ω → α) : ℝ :=
  ∑ a ∈ univ.image X, negMulLog (law μ X a)

/-- Conditional entropy `H(X|Y) = H(X,Y) − H(Y)`. -/
def condEnt (μ : FinProb Ω) (X : Ω → α) (Y : Ω → β) : ℝ :=
  ent μ (fun ω => (X ω, Y ω)) - ent μ Y

/-- Conditional mutual information `I(X;Y|Z) = H(X|Z) − H(X|Y,Z)`. -/
def cmi (μ : FinProb Ω) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) : ℝ :=
  condEnt μ X Z - condEnt μ X (fun ω => (Y ω, Z ω))

namespace InfoAux

theorem ite_w_nonneg (μ : FinProb Ω) (p : Prop) [Decidable p] (ω : Ω) :
    0 ≤ if p then μ.w ω else 0 := by
  by_cases hp : p
  · rw [ite_eq_left hp]
    exact μ.nonneg ω
  · exact le_of_eq (ite_eq_right hp).symm

/-- A copy of `sum_comp`: a mean of a function of `X`, grouped by the values of `X`. -/
theorem sum_comp (μ : FinProb Ω) (X : Ω → α) (f : α → ℝ) :
    ∑ ω, μ.w ω * f (X ω) = ∑ a ∈ univ.image X, law μ X a * f a := by
  calc ∑ ω, μ.w ω * f (X ω)
      = ∑ ω, ∑ a ∈ univ.image X, if X ω = a then μ.w ω * f a else 0 := by
        refine Finset.sum_congr rfl (fun ω _ => ?_)
        rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_image_of_mem X (Finset.mem_univ ω))]
    _ = ∑ a ∈ univ.image X, ∑ ω, if X ω = a then μ.w ω * f a else 0 := Finset.sum_comm
    _ = ∑ a ∈ univ.image X, law μ X a * f a := by
        refine Finset.sum_congr rfl (fun a _ => ?_)
        unfold law
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl (fun ω _ => ?_)
        by_cases hx : X ω = a
        · rw [ite_eq_left hx, ite_eq_left hx]
        · rw [ite_eq_right hx, ite_eq_right hx, zero_mul]

theorem law_le_of_imp (μ : FinProb Ω) (X : Ω → α) (Y : Ω → β) {a : α} {b : β}
    (h : ∀ ω, X ω = a → Y ω = b) : law μ X a ≤ law μ Y b := by
  unfold law
  refine Finset.sum_le_sum (fun ω _ => ?_)
  by_cases hx : X ω = a
  · exact le_of_eq (by rw [ite_eq_left hx, ite_eq_left (h ω hx)])
  · rw [ite_eq_right hx]
    exact ite_w_nonneg μ _ ω

theorem law_le_one (μ : FinProb Ω) (X : Ω → α) (a : α) : law μ X a ≤ 1 := by
  unfold law
  rw [← μ.sum_one]
  refine Finset.sum_le_sum (fun ω _ => ?_)
  by_cases hx : X ω = a
  · exact le_of_eq (ite_eq_left hx)
  · rw [ite_eq_right hx]
    exact μ.nonneg ω

end InfoAux

theorem law_nonneg (μ : FinProb Ω) (X : Ω → α) (a : α) : 0 ≤ law μ X a := by
  unfold law
  exact Finset.sum_nonneg (fun ω _ => InfoAux.ite_w_nonneg μ _ ω)

theorem sum_law (μ : FinProb Ω) (X : Ω → α) : ∑ a ∈ univ.image X, law μ X a = 1 := by
  have h := InfoAux.sum_comp μ X (fun _ => 1)
  simp only [mul_one] at h
  rw [← μ.sum_one]
  exact h.symm

theorem law_eq_zero (μ : FinProb Ω) (X : Ω → α) {a : α} (ha : a ∉ univ.image X) :
    law μ X a = 0 := by
  unfold law
  exact Finset.sum_eq_zero (fun ω _ =>
    ite_eq_right (fun h => ha (Finset.mem_image.2 ⟨ω, Finset.mem_univ ω, h⟩)))

theorem law_pos (μ : FinProb Ω) (X : Ω → α) {ω : Ω} (h : 0 < μ.w ω) : 0 < law μ X (X ω) := by
  refine lt_of_lt_of_le h ?_
  unfold law
  calc μ.w ω = (if X ω = X ω then μ.w ω else 0) := (ite_eq_left (rfl : X ω = X ω)).symm
    _ ≤ ∑ ω', if X ω' = X ω then μ.w ω' else 0 :=
      Finset.single_le_sum (fun ω' _ => InfoAux.ite_w_nonneg μ (X ω' = X ω) ω')
        (Finset.mem_univ ω)

/-- A mean of a function of `X`, grouped by the values of `X`. -/
theorem sum_comp (μ : FinProb Ω) (X : Ω → α) (f : α → ℝ) :
    ∑ ω, μ.w ω * f (X ω) = ∑ a ∈ univ.image X, law μ X a * f a := by
  exact InfoAux.sum_comp μ X f

/-- Summing out the second component. -/
theorem sum_law_pair (μ : FinProb Ω) (X : Ω → α) (Y : Ω → β) (a : α) :
    ∑ b ∈ univ.image Y, law μ (fun ω => (X ω, Y ω)) (a, b) = law μ X a := by
  unfold law
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun ω _ => ?_)
  by_cases hx : X ω = a
  · rw [ite_eq_left hx, Finset.sum_eq_single (Y ω)]
    · exact ite_eq_left (congrArg (fun x => (x, Y ω)) hx)
    · intro b _ hb
      exact ite_eq_right (by intro h; exact hb (congrArg Prod.snd h).symm)
    · intro h
      exact absurd (Finset.mem_image_of_mem Y (Finset.mem_univ ω)) h
  · rw [ite_eq_right hx]
    exact Finset.sum_eq_zero (fun b _ => ite_eq_right (by intro h; exact hx (congrArg Prod.fst h)))

/-- Entropy is the mean of `−log p(X)`. -/
theorem ent_eq_pointwise (μ : FinProb Ω) (X : Ω → α) :
    ent μ X = -∑ ω, μ.w ω * log (law μ X (X ω)) := by
  rw [sum_comp μ X (fun a => log (law μ X a)), ent, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  simp only [Real.negMulLog, neg_mul]

namespace InfoAux

/-- If the fibres of `X` refine those of `Y`, then `Y` has no more entropy. -/
theorem ent_le_of_fib (μ : FinProb Ω) (X : Ω → α) (Y : Ω → β)
    (h : ∀ ω ω', X ω' = X ω → Y ω' = Y ω) : ent μ Y ≤ ent μ X := by
  rw [ent_eq_pointwise μ X, ent_eq_pointwise μ Y, neg_le_neg_iff]
  refine Finset.sum_le_sum (fun ω _ => ?_)
  rcases (μ.nonneg ω).eq_or_lt with h0 | hpos
  · rw [← h0]
    simp
  · exact mul_le_mul_of_nonneg_left
      (Real.log_le_log (law_pos μ X hpos) (law_le_of_imp μ X Y (fun ω' => h ω ω'))) hpos.le

/-- Variables with the same fibres have the same entropy. -/
theorem ent_congr_fib (μ : FinProb Ω) (X : Ω → α) (Y : Ω → β)
    (h : ∀ ω ω', X ω = X ω' ↔ Y ω = Y ω') : ent μ X = ent μ Y :=
  le_antisymm (ent_le_of_fib μ Y X (fun ω ω' h' => (h ω' ω).2 h'))
    (ent_le_of_fib μ X Y (fun ω ω' h' => (h ω' ω).1 h'))

theorem fib_of_inv {O A B : Type*} (X : O → A) (Y : O → B) (f : A → B) (g : B → A)
    (hf : ∀ ω, Y ω = f (X ω)) (hg : ∀ ω, X ω = g (Y ω)) (ω ω' : O) :
    X ω = X ω' ↔ Y ω = Y ω' :=
  ⟨fun h => by rw [hf ω, hf ω', h], fun h => by rw [hg ω, hg ω', h]⟩

theorem sum_log_div (μ : FinProb Ω) (A B : Ω → ℝ) (hA : ∀ ω, 0 < μ.w ω → 0 < A ω)
    (hB : ∀ ω, 0 < μ.w ω → 0 < B ω) :
    ∑ ω, μ.w ω * log (A ω / B ω) = ∑ ω, μ.w ω * log (A ω) - ∑ ω, μ.w ω * log (B ω) := by
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun ω _ => ?_)
  rcases (μ.nonneg ω).eq_or_lt with h0 | hpos
  · rw [← h0]
    ring
  · rw [Real.log_div (hA ω hpos).ne' (hB ω hpos).ne']
    ring

theorem sum_log_mul_div (μ : FinProb Ω) (A B C : Ω → ℝ) (hA : ∀ ω, 0 < μ.w ω → 0 < A ω)
    (hB : ∀ ω, 0 < μ.w ω → 0 < B ω) (hC : ∀ ω, 0 < μ.w ω → 0 < C ω) :
    ∑ ω, μ.w ω * log (A ω * B ω / C ω) =
      ∑ ω, μ.w ω * log (A ω) + ∑ ω, μ.w ω * log (B ω) - ∑ ω, μ.w ω * log (C ω) := by
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun ω _ => ?_)
  rcases (μ.nonneg ω).eq_or_lt with h0 | hpos
  · rw [← h0]
    ring
  · rw [Real.log_div (mul_pos (hA ω hpos) (hB ω hpos)).ne' (hC ω hpos).ne',
      Real.log_mul (hA ω hpos).ne' (hB ω hpos).ne']
    ring

end InfoAux

theorem ent_nonneg (μ : FinProb Ω) (X : Ω → α) : 0 ≤ ent μ X := by
  unfold ent
  exact Finset.sum_nonneg (fun a _ =>
    Real.negMulLog_nonneg (law_nonneg μ X a) (InfoAux.law_le_one μ X a))

/-- Gibbs' inequality, against weights `r` of total at most one that are positive wherever `X`
lands with positive weight. -/
theorem gibbs (μ : FinProb Ω) (X : Ω → α) (r : α → ℝ) (hr0 : ∀ a, 0 ≤ r a)
    (hr : ∀ ω, 0 < μ.w ω → 0 < r (X ω)) (hsum : ∑ a ∈ univ.image X, r a ≤ 1) :
    ent μ X ≤ -∑ ω, μ.w ω * log (r (X ω)) := by
  have key : ∀ ω, μ.w ω * log (r (X ω)) - μ.w ω * log (law μ X (X ω)) ≤
      μ.w ω * (r (X ω) / law μ X (X ω)) - μ.w ω := by
    intro ω
    rcases (μ.nonneg ω).eq_or_lt with h0 | hpos
    · rw [← h0]
      simp
    · have hp := law_pos μ X hpos
      have hrp := hr ω hpos
      have h1 : log (r (X ω)) - log (law μ X (X ω)) ≤ r (X ω) / law μ X (X ω) - 1 := by
        rw [← Real.log_div hrp.ne' hp.ne']
        exact Real.log_le_sub_one_of_pos (div_pos hrp hp)
      have h2 := mul_le_mul_of_nonneg_left h1 hpos.le
      have e1 : μ.w ω * log (r (X ω)) - μ.w ω * log (law μ X (X ω)) =
          μ.w ω * (log (r (X ω)) - log (law μ X (X ω))) := by ring
      have e2 : μ.w ω * (r (X ω) / law μ X (X ω)) - μ.w ω =
          μ.w ω * (r (X ω) / law μ X (X ω) - 1) := by ring
      rw [e1, e2]
      exact h2
  have h2 : ∑ ω, μ.w ω * (r (X ω) / law μ X (X ω)) ≤ 1 := by
    have hc : ∑ ω, μ.w ω * (r (X ω) / law μ X (X ω)) =
        ∑ a ∈ univ.image X, law μ X a * (r a / law μ X a) :=
      sum_comp μ X (fun a => r a / law μ X a)
    rw [hc]
    refine le_trans (Finset.sum_le_sum (fun a _ => ?_)) hsum
    rcases (law_nonneg μ X a).eq_or_lt with h0 | hpos
    · rw [← h0, zero_mul]
      exact hr0 a
    · exact le_of_eq (mul_div_cancel₀ (r a) hpos.ne')
  have h3 : ∑ ω, (μ.w ω * log (r (X ω)) - μ.w ω * log (law μ X (X ω))) ≤
      ∑ ω, (μ.w ω * (r (X ω) / law μ X (X ω)) - μ.w ω) :=
    Finset.sum_le_sum (fun ω _ => key ω)
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, μ.sum_one] at h3
  rw [ent_eq_pointwise]
  linarith

theorem ent_le_log_card [Fintype α] (μ : FinProb Ω) (X : Ω → α) :
    ent μ X ≤ log (Fintype.card α) := by
  obtain ⟨ω₀, -⟩ : (univ : Finset Ω).Nonempty := by
    rcases Finset.eq_empty_or_nonempty (univ : Finset Ω) with h | h
    · have h1 := μ.sum_one
      rw [h, Finset.sum_empty] at h1
      exact absurd h1 zero_ne_one
    · exact h
  have hc : (0 : ℝ) < Fintype.card α := Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨X ω₀⟩)
  have hsum : ∑ _a ∈ univ.image X, (1 / (Fintype.card α : ℝ)) ≤ 1 := by
    rw [Finset.sum_const, nsmul_eq_mul]
    have h1 : ((univ.image X).card : ℝ) ≤ Fintype.card α :=
      Nat.cast_le.2 (Finset.card_le_univ _)
    calc ((univ.image X).card : ℝ) * (1 / (Fintype.card α : ℝ))
        ≤ (Fintype.card α : ℝ) * (1 / (Fintype.card α : ℝ)) :=
          mul_le_mul_of_nonneg_right h1 (one_div_pos.2 hc).le
      _ = 1 := mul_one_div_cancel hc.ne'
  have hg : ent μ X ≤ -∑ ω, μ.w ω * log (1 / (Fintype.card α : ℝ)) :=
    gibbs μ X (fun _ => 1 / (Fintype.card α : ℝ)) (fun _ => (one_div_pos.2 hc).le)
      (fun _ _ => one_div_pos.2 hc) hsum
  have he : -∑ ω, μ.w ω * log (1 / (Fintype.card α : ℝ)) = log (Fintype.card α) := by
    rw [← Finset.sum_mul, μ.sum_one, one_div, Real.log_inv]
    ring
  exact hg.trans he.le

/-- Entropy does not change under a relabelling with an inverse on the values taken. -/
theorem ent_congr (μ : FinProb Ω) (X : Ω → α) (Y : Ω → β) (f : α → β) (g : β → α)
    (hf : ∀ ω, Y ω = f (X ω)) (hg : ∀ ω, X ω = g (Y ω)) : ent μ X = ent μ Y := by
  exact InfoAux.ent_congr_fib μ X Y (InfoAux.fib_of_inv X Y f g hf hg)

/-- A function of a variable has no more entropy. -/
theorem ent_comp_le (μ : FinProb Ω) (X : Ω → α) (f : α → β) :
    ent μ (fun ω => f (X ω)) ≤ ent μ X := by
  exact InfoAux.ent_le_of_fib μ X (fun ω => f (X ω)) (fun _ _ h => congrArg f h)

/-- Conditional entropy is the mean of `−log p(X|Y)`. -/
theorem condEnt_eq_pointwise (μ : FinProb Ω) (X : Ω → α) (Y : Ω → β) :
    condEnt μ X Y =
      -∑ ω, μ.w ω * log (law μ (fun ω => (X ω, Y ω)) (X ω, Y ω) / law μ Y (Y ω)) := by
  have h1 : ∑ ω, μ.w ω * log (law μ (fun ω => (X ω, Y ω)) (X ω, Y ω) / law μ Y (Y ω)) =
      ∑ ω, μ.w ω * log (law μ (fun ω => (X ω, Y ω)) (X ω, Y ω)) -
        ∑ ω, μ.w ω * log (law μ Y (Y ω)) :=
    InfoAux.sum_log_div μ (fun ω => law μ (fun ω => (X ω, Y ω)) (X ω, Y ω))
      (fun ω => law μ Y (Y ω)) (fun _ hω => law_pos μ (fun ω => (X ω, Y ω)) hω)
      (fun _ hω => law_pos μ Y hω)
  have h2 : ent μ (fun ω => (X ω, Y ω)) =
      -∑ ω, μ.w ω * log (law μ (fun ω => (X ω, Y ω)) (X ω, Y ω)) := ent_eq_pointwise μ _
  have h3 : ent μ Y = -∑ ω, μ.w ω * log (law μ Y (Y ω)) := ent_eq_pointwise μ Y
  unfold condEnt
  linarith

namespace InfoAux

/-- Summing out the first component. -/
theorem sum_law_pair' (μ : FinProb Ω) (X : Ω → α) (Y : Ω → β) (b : β) :
    ∑ a ∈ univ.image X, law μ (fun ω => (X ω, Y ω)) (a, b) = law μ Y b := by
  unfold law
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun ω _ => ?_)
  by_cases hy : Y ω = b
  · rw [ite_eq_left hy, Finset.sum_eq_single (X ω)]
    · exact ite_eq_left (congrArg (fun y => (X ω, y)) hy)
    · intro a _ ha
      exact ite_eq_right (by intro h; exact ha (congrArg Prod.fst h).symm)
    · intro h
      exact absurd (Finset.mem_image_of_mem X (Finset.mem_univ ω)) h
  · rw [ite_eq_right hy]
    exact Finset.sum_eq_zero (fun a _ => ite_eq_right (by intro h; exact hy (congrArg Prod.snd h)))

/-- The weights `p(x,z) p(y,z) / p(z)` have total at most one on the values of `(X, Y, Z)`. -/
theorem sum_ssa_le_one (μ : FinProb Ω) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ)
    (r : α × β × γ → ℝ) (hr : ∀ x y z, r (x, y, z) =
      law μ (fun ω => (X ω, Z ω)) (x, z) * law μ (fun ω => (Y ω, Z ω)) (y, z) / law μ Z z)
    (hr0 : ∀ t, 0 ≤ r t) :
    ∑ t ∈ univ.image (fun ω => (X ω, Y ω, Z ω)), r t ≤ 1 := by
  calc ∑ t ∈ univ.image (fun ω => (X ω, Y ω, Z ω)), r t
      ≤ ∑ t ∈ univ.image X ×ˢ (univ.image Y ×ˢ univ.image Z), r t := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun t _ _ => hr0 t)
        intro t ht
        obtain ⟨ω, -, rfl⟩ := Finset.mem_image.1 ht
        exact Finset.mem_product.2 ⟨Finset.mem_image_of_mem X (Finset.mem_univ ω),
          Finset.mem_product.2 ⟨Finset.mem_image_of_mem Y (Finset.mem_univ ω),
            Finset.mem_image_of_mem Z (Finset.mem_univ ω)⟩⟩
    _ = ∑ x ∈ univ.image X, ∑ z ∈ univ.image Z, ∑ y ∈ univ.image Y, r (x, y, z) := by
        rw [Finset.sum_product]
        refine Finset.sum_congr rfl (fun x _ => ?_)
        rw [Finset.sum_product]
        exact Finset.sum_comm
    _ ≤ ∑ x ∈ univ.image X, ∑ z ∈ univ.image Z, law μ (fun ω => (X ω, Z ω)) (x, z) := by
        refine Finset.sum_le_sum (fun x _ => Finset.sum_le_sum (fun z _ => ?_))
        rw [Finset.sum_congr rfl (fun y _ => hr x y z), ← Finset.sum_div, ← Finset.mul_sum,
          sum_law_pair' μ Y Z z]
        rcases (law_nonneg μ Z z).eq_or_lt with h0 | hpos
        · rw [← h0, div_zero]
          exact law_nonneg _ _ _
        · exact le_of_eq (mul_div_cancel_right₀ _ hpos.ne')
    _ = ∑ x ∈ univ.image X, law μ X x :=
        Finset.sum_congr rfl (fun x _ => sum_law_pair μ X Z x)
    _ = 1 := sum_law μ X

/-- `H(X,Z) + H(Y,Z) − H(Z)` as the mean of `−log (p(x,z) p(y,z) / p(z))`. -/
theorem ent_ssa_eq (μ : FinProb Ω) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    -∑ ω, μ.w ω * log (law μ (fun ω => (X ω, Z ω)) (X ω, Z ω) *
      law μ (fun ω => (Y ω, Z ω)) (Y ω, Z ω) / law μ Z (Z ω)) =
    ent μ (fun ω => (X ω, Z ω)) + ent μ (fun ω => (Y ω, Z ω)) - ent μ Z := by
  have hs : ∑ ω, μ.w ω * log (law μ (fun ω => (X ω, Z ω)) (X ω, Z ω) *
        law μ (fun ω => (Y ω, Z ω)) (Y ω, Z ω) / law μ Z (Z ω)) =
      ∑ ω, μ.w ω * log (law μ (fun ω => (X ω, Z ω)) (X ω, Z ω)) +
        ∑ ω, μ.w ω * log (law μ (fun ω => (Y ω, Z ω)) (Y ω, Z ω)) -
        ∑ ω, μ.w ω * log (law μ Z (Z ω)) :=
    sum_log_mul_div μ (fun ω => law μ (fun ω => (X ω, Z ω)) (X ω, Z ω))
      (fun ω => law μ (fun ω => (Y ω, Z ω)) (Y ω, Z ω)) (fun ω => law μ Z (Z ω))
      (fun _ hω => law_pos μ (fun ω => (X ω, Z ω)) hω)
      (fun _ hω => law_pos μ (fun ω => (Y ω, Z ω)) hω) (fun _ hω => law_pos μ Z hω)
  have e2 : ent μ (fun ω => (X ω, Z ω)) =
      -∑ ω, μ.w ω * log (law μ (fun ω => (X ω, Z ω)) (X ω, Z ω)) := ent_eq_pointwise μ _
  have e3 : ent μ (fun ω => (Y ω, Z ω)) =
      -∑ ω, μ.w ω * log (law μ (fun ω => (Y ω, Z ω)) (Y ω, Z ω)) := ent_eq_pointwise μ _
  have e4 : ent μ Z = -∑ ω, μ.w ω * log (law μ Z (Z ω)) := ent_eq_pointwise μ Z
  rw [hs, e2, e3, e4]
  ring

end InfoAux

/-- Strong subadditivity. -/
theorem cmi_nonneg (μ : FinProb Ω) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) : 0 ≤ cmi μ X Y Z := by
  obtain ⟨r, hr⟩ : ∃ r : α × β × γ → ℝ, ∀ x y z, r (x, y, z) =
      law μ (fun ω => (X ω, Z ω)) (x, z) * law μ (fun ω => (Y ω, Z ω)) (y, z) / law μ Z z :=
    ⟨fun t => law μ (fun ω => (X ω, Z ω)) (t.1, t.2.2) *
      law μ (fun ω => (Y ω, Z ω)) (t.2.1, t.2.2) / law μ Z t.2.2, fun _ _ _ => rfl⟩
  have hr0 : ∀ t, 0 ≤ r t := by
    rintro ⟨x, y, z⟩
    rw [hr]
    exact div_nonneg (mul_nonneg (law_nonneg _ _ _) (law_nonneg _ _ _)) (law_nonneg _ _ _)
  have hrpos : ∀ ω, 0 < μ.w ω → 0 < r (X ω, Y ω, Z ω) := by
    intro ω hω
    rw [hr]
    exact div_pos (mul_pos (law_pos μ (fun ω => (X ω, Z ω)) hω)
      (law_pos μ (fun ω => (Y ω, Z ω)) hω)) (law_pos μ Z hω)
  have hg : ent μ (fun ω => (X ω, Y ω, Z ω)) ≤ -∑ ω, μ.w ω * log (r (X ω, Y ω, Z ω)) :=
    gibbs μ (fun ω => (X ω, Y ω, Z ω)) r hr0 hrpos (InfoAux.sum_ssa_le_one μ X Y Z r hr hr0)
  have hs : -∑ ω, μ.w ω * log (r (X ω, Y ω, Z ω)) =
      ent μ (fun ω => (X ω, Z ω)) + ent μ (fun ω => (Y ω, Z ω)) - ent μ Z := by
    simp only [hr]
    exact InfoAux.ent_ssa_eq μ X Y Z
  simp only [cmi, condEnt]
  linarith

theorem condEnt_nonneg (μ : FinProb Ω) (X : Ω → α) (Y : Ω → β) : 0 ≤ condEnt μ X Y := by
  have h : ent μ Y ≤ ent μ (fun ω => (X ω, Y ω)) :=
    InfoAux.ent_le_of_fib μ (fun ω => (X ω, Y ω)) Y (fun _ _ h => congrArg Prod.snd h)
  unfold condEnt
  linarith

namespace InfoAux

theorem ent_const (μ : FinProb Ω) (c : γ) : ent μ (fun _ : Ω => c) = 0 := by
  have h : law μ (fun _ : Ω => c) c = 1 := by
    unfold law
    rw [← μ.sum_one]
    exact Finset.sum_congr rfl (fun ω _ => ite_eq_left rfl)
  have h2 : ∀ ω : Ω, μ.w ω * log (law μ (fun _ : Ω => c) c) = 0 := fun ω => by
    rw [h, Real.log_one, mul_zero]
  rw [ent_eq_pointwise, Finset.sum_congr rfl (fun ω _ => h2 ω), Finset.sum_const_zero, neg_zero]

theorem pair_unit_iff {A : Type*} (a a' : A) : (a, ()) = (a', ()) ↔ a = a' :=
  ⟨fun h => congrArg Prod.fst h, fun h => by rw [h]⟩

theorem pair_iff_left {A B C : Type*} (b b' : B) {a a' : A} {c c' : C} (h : a = a' ↔ c = c') :
    (a, b) = (a', b') ↔ (c, b) = (c', b') := by
  simp only [Prod.mk.injEq]
  exact and_congr h Iff.rfl

theorem pair_iff_right {A B C : Type*} (a a' : A) {b b' : B} {c c' : C} (h : b = b' ↔ c = c') :
    (a, b) = (a', b') ↔ (a, c) = (a', c') := by
  simp only [Prod.mk.injEq]
  exact and_congr Iff.rfl h

theorem pair_swap_iff {A B : Type*} (a a' : A) (b b' : B) :
    (a, b) = (a', b') ↔ (b, a) = (b', a') := by
  simp only [Prod.mk.injEq]
  exact and_comm

theorem pair_assoc_iff {A B C : Type*} (a a' : A) (b b' : B) (c c' : C) :
    ((a, b), c) = ((a', b'), c') ↔ (a, (b, c)) = (a', (b', c')) := by
  simp only [Prod.mk.injEq]
  exact and_assoc

/-- Relabelling the conditioning variable, through equal fibres. -/
theorem condEnt_congr_fib (μ : FinProb Ω) (X : Ω → α) (Y : Ω → β) (Y' : Ω → γ)
    (h : ∀ ω ω', Y ω = Y ω' ↔ Y' ω = Y' ω') : condEnt μ X Y = condEnt μ X Y' := by
  have h1 : ent μ (fun ω => (X ω, Y ω)) = ent μ (fun ω => (X ω, Y' ω)) :=
    ent_congr_fib μ _ _ (fun ω ω' => pair_iff_right (X ω) (X ω') (h ω ω'))
  unfold condEnt
  rw [h1, ent_congr_fib μ Y Y' h]

theorem mul_log_div_eq (P q : ℝ) (hPq : q = 0 → P = 0) :
    P * log (P / q) = -(q * negMulLog (P / q)) := by
  by_cases hq : q = 0
  · rw [hPq hq, hq]
    simp
  · have e : q * (P / q) = P := mul_div_cancel₀ P hq
    calc P * log (P / q) = q * (P / q) * log (P / q) := by rw [e]
      _ = -(q * negMulLog (P / q)) := by
        rw [Real.negMulLog]
        ring

end InfoAux

theorem condEnt_le_ent (μ : FinProb Ω) (X : Ω → α) (Y : Ω → β) : condEnt μ X Y ≤ ent μ X := by
  have h := cmi_nonneg μ X Y (fun _ => ())
  have h1 : condEnt μ X (fun ω => (Y ω, ())) = condEnt μ X Y :=
    InfoAux.condEnt_congr_fib μ X _ _ (fun ω ω' => InfoAux.pair_unit_iff (Y ω) (Y ω'))
  have h2 : ent μ (fun ω => (X ω, ())) = ent μ X :=
    InfoAux.ent_congr_fib μ _ _ (fun ω ω' => InfoAux.pair_unit_iff (X ω) (X ω'))
  have h3 : ent μ (fun _ : Ω => ()) = 0 := InfoAux.ent_const μ ()
  simp only [cmi] at h
  rw [h1] at h
  simp only [condEnt] at h ⊢
  linarith

theorem condEnt_le_log_card [Fintype α] (μ : FinProb Ω) (X : Ω → α) (Y : Ω → β) :
    condEnt μ X Y ≤ log (Fintype.card α) := by
  exact (condEnt_le_ent μ X Y).trans (ent_le_log_card μ X)

/-- Conditioning on more reduces entropy (the extra variable first). -/
theorem condEnt_mono (μ : FinProb Ω) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    condEnt μ X (fun ω => (Y ω, Z ω)) ≤ condEnt μ X Z := by
  have h := cmi_nonneg μ X Y Z
  unfold cmi at h
  linarith

/-- Conditioning on more reduces entropy (the extra variable second). -/
theorem condEnt_mono' (μ : FinProb Ω) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    condEnt μ X (fun ω => (Y ω, Z ω)) ≤ condEnt μ X Y := by
  have h := cmi_nonneg μ X Z Y
  have h1 : condEnt μ X (fun ω => (Z ω, Y ω)) = condEnt μ X (fun ω => (Y ω, Z ω)) :=
    InfoAux.condEnt_congr_fib μ X _ _
      (fun ω ω' => InfoAux.pair_swap_iff (Z ω) (Z ω') (Y ω) (Y ω'))
  unfold cmi at h
  linarith

/-- Relabelling the conditioning variable. -/
theorem condEnt_congr_right (μ : FinProb Ω) (X : Ω → α) (Y : Ω → β) (Y' : Ω → γ)
    (f : β → γ) (g : γ → β) (hf : ∀ ω, Y' ω = f (Y ω)) (hg : ∀ ω, Y ω = g (Y' ω)) :
    condEnt μ X Y = condEnt μ X Y' := by
  exact InfoAux.condEnt_congr_fib μ X Y Y' (InfoAux.fib_of_inv Y Y' f g hf hg)

/-- Relabelling the middle variable of a conditional mutual information. -/
theorem cmi_congr_mid (μ : FinProb Ω) (X : Ω → α) (Y : Ω → β) (Y' : Ω → δ) (Z : Ω → γ)
    (f : β → δ) (g : δ → β) (hf : ∀ ω, Y' ω = f (Y ω)) (hg : ∀ ω, Y ω = g (Y' ω)) :
    cmi μ X Y Z = cmi μ X Y' Z := by
  have h : condEnt μ X (fun ω => (Y ω, Z ω)) = condEnt μ X (fun ω => (Y' ω, Z ω)) :=
    InfoAux.condEnt_congr_fib μ X _ _ (fun ω ω' =>
      InfoAux.pair_iff_left (Z ω) (Z ω') (InfoAux.fib_of_inv Y Y' f g hf hg ω ω'))
  unfold cmi
  rw [h]

/-- Relabelling the conditioning variable of a conditional mutual information. -/
theorem cmi_congr_right (μ : FinProb Ω) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) (Z' : Ω → δ)
    (f : γ → δ) (g : δ → γ) (hf : ∀ ω, Z' ω = f (Z ω)) (hg : ∀ ω, Z ω = g (Z' ω)) :
    cmi μ X Y Z = cmi μ X Y Z' := by
  have h1 : condEnt μ X Z = condEnt μ X Z' :=
    InfoAux.condEnt_congr_fib μ X Z Z' (InfoAux.fib_of_inv Z Z' f g hf hg)
  have h2 : condEnt μ X (fun ω => (Y ω, Z ω)) = condEnt μ X (fun ω => (Y ω, Z' ω)) :=
    InfoAux.condEnt_congr_fib μ X _ _ (fun ω ω' =>
      InfoAux.pair_iff_right (Y ω) (Y ω') (InfoAux.fib_of_inv Z Z' f g hf hg ω ω'))
  unfold cmi
  rw [h1, h2]

/-- Chain rule. -/
theorem cmi_pair (μ : FinProb Ω) (X : Ω → α) (Y : Ω → β) (W : Ω → δ) (Z : Ω → γ) :
    cmi μ X (fun ω => (Y ω, W ω)) Z = cmi μ X W Z + cmi μ X Y (fun ω => (W ω, Z ω)) := by
  have h : condEnt μ X (fun ω => ((Y ω, W ω), Z ω)) =
      condEnt μ X (fun ω => (Y ω, (W ω, Z ω))) :=
    InfoAux.condEnt_congr_fib μ X _ _
      (fun ω ω' => InfoAux.pair_assoc_iff (Y ω) (Y ω') (W ω) (W ω') (Z ω) (Z ω'))
  simp only [cmi]
  linarith

/-- Conditional entropy is the mean entropy of the conditional laws. -/
theorem condEnt_eq_sum (μ : FinProb Ω) (X : Ω → α) (Y : Ω → β) :
    condEnt μ X Y = ∑ b ∈ univ.image Y, law μ Y b *
      ∑ a ∈ univ.image X, negMulLog (law μ (fun ω => (X ω, Y ω)) (a, b) / law μ Y b) := by
  have h1 : ∑ ω, μ.w ω * log (law μ (fun ω => (X ω, Y ω)) (X ω, Y ω) / law μ Y (Y ω)) =
      ∑ t ∈ univ.image (fun ω => (X ω, Y ω)),
        law μ (fun ω => (X ω, Y ω)) t * log (law μ (fun ω => (X ω, Y ω)) t / law μ Y t.2) :=
    sum_comp μ (fun ω => (X ω, Y ω))
      (fun t => log (law μ (fun ω => (X ω, Y ω)) t / law μ Y t.2))
  have h2 : ∑ t ∈ univ.image (fun ω => (X ω, Y ω)),
        law μ (fun ω => (X ω, Y ω)) t * log (law μ (fun ω => (X ω, Y ω)) t / law μ Y t.2) =
      ∑ t ∈ univ.image X ×ˢ univ.image Y,
        law μ (fun ω => (X ω, Y ω)) t * log (law μ (fun ω => (X ω, Y ω)) t / law μ Y t.2) := by
    refine Finset.sum_subset ?_ (fun t _ ht => ?_)
    · intro t ht
      obtain ⟨ω, -, rfl⟩ := Finset.mem_image.1 ht
      exact Finset.mem_product.2 ⟨Finset.mem_image_of_mem X (Finset.mem_univ ω),
        Finset.mem_image_of_mem Y (Finset.mem_univ ω)⟩
    · rw [law_eq_zero μ _ ht, zero_mul]
  have hle : ∀ a b, law μ (fun ω => (X ω, Y ω)) (a, b) ≤ law μ Y b := fun _ _ =>
    InfoAux.law_le_of_imp μ (fun ω => (X ω, Y ω)) Y (fun _ h => congrArg Prod.snd h)
  have h3 : ∀ a b, law μ (fun ω => (X ω, Y ω)) (a, b) *
      log (law μ (fun ω => (X ω, Y ω)) (a, b) / law μ Y b) =
      -(law μ Y b * negMulLog (law μ (fun ω => (X ω, Y ω)) (a, b) / law μ Y b)) := fun a b =>
    InfoAux.mul_log_div_eq _ _ (fun hq => le_antisymm ((hle a b).trans hq.le) (law_nonneg _ _ _))
  rw [condEnt_eq_pointwise, h1, h2, Finset.sum_product_right, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  exact (congrArg Neg.neg (h3 a b)).trans (neg_neg _)

/-- Conditional independence gives zero conditional mutual information. -/
theorem cmi_eq_zero_of_factor (μ : FinProb Ω) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ)
    (h : ∀ a b c, law μ (fun ω => (X ω, Y ω, Z ω)) (a, b, c) * law μ Z c =
      law μ (fun ω => (X ω, Z ω)) (a, c) * law μ (fun ω => (Y ω, Z ω)) (b, c)) :
    cmi μ X Y Z = 0 := by
  have hP : ∑ ω, μ.w ω * log (law μ (fun ω => (X ω, Y ω, Z ω)) (X ω, Y ω, Z ω)) =
      ∑ ω, μ.w ω * log (law μ (fun ω => (X ω, Z ω)) (X ω, Z ω) *
        law μ (fun ω => (Y ω, Z ω)) (Y ω, Z ω) / law μ Z (Z ω)) := by
    refine Finset.sum_congr rfl (fun ω _ => ?_)
    rcases (μ.nonneg ω).eq_or_lt with h0 | hpos
    · rw [← h0, zero_mul, zero_mul]
    · rw [← h (X ω) (Y ω) (Z ω), mul_div_cancel_right₀ _ (law_pos μ Z hpos).ne']
  have e1 : ent μ (fun ω => (X ω, Y ω, Z ω)) =
      -∑ ω, μ.w ω * log (law μ (fun ω => (X ω, Y ω, Z ω)) (X ω, Y ω, Z ω)) :=
    ent_eq_pointwise μ _
  have hs := InfoAux.ent_ssa_eq μ X Y Z
  simp only [cmi, condEnt]
  linarith

end E18
