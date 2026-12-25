module

public import E18.Info

/-!
# Continuity of conditional mutual information

If no test tells `(X₁, Y₁, C₁)` from `(X₂, Y₂, C₂)` with advantage more than `δ`, then
`I(X₂; Y₂ | C₂) ≤ I(X₁; Y₁ | C₁) + δ log |α| + 2 log 2`, where `X₁` and `X₂` take values in the
finite type `α` (`cmi_le_of_tests`). The proof couples the two laws so that the triples differ with
probability at most `δ`, and conditions on the event that they differ.

Steps (namespace `FormContAux`):
* `cmi_eq_of_law`: `I(X;Y|Z)` depends only on the law of `(X, Y, Z)`.
* `cmi_cond_bool`: adding a binary variable `E` to the condition moves `I(X;Y|Z)` by at most
  `log 2`.
* `cmi_split_bool`, `rcmi_eq`: `I(X;Y|Z,E)` is the sum over `e` of `P(E = e) I(X;Y|Z, E = e)`
  (`rcmi μ E e X Y Z` is the summand, `condP μ E e` the conditioned space).
* `cmi_le_of_agree`: if two triples agree off `{E = true}`, their `I` differ by at most
  `P(E = true) log |α| + 2 log 2`.
* `cpl`: the maximal coupling of the laws `p`, `q` of two variables, on pairs of values; the
  variables differ with probability at most `cplTv = Σ (p − min(p, q))`, which a test bounds
  (`cplTv_le`).
-/

@[expose] public noncomputable section
namespace E18

namespace FormContAux

open Real Finset

section Law

variable {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω']
variable {α β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]

/-- A mean of a function of `X`, grouped by the values in any superset of the image of `X`. -/
theorem sum_comp_of_sub (μ : FinProb Ω) (X : Ω → α) (f : α → ℝ) {S : Finset α}
    (hS : univ.image X ⊆ S) : ∑ ω, μ.w ω * f (X ω) = ∑ a ∈ S, law μ X a * f a := by
  rw [E18.sum_comp μ X f]
  exact Finset.sum_subset hS (fun a _ ha => by rw [law_eq_zero μ X ha, zero_mul])

theorem law_eq_sum_ind (μ : FinProb Ω) (X : Ω → α) (a : α) :
    law μ X a = ∑ ω, μ.w ω * (if X ω = a then 1 else 0) := by
  unfold law
  refine Finset.sum_congr rfl (fun ω _ => ?_)
  by_cases h : X ω = a
  · rw [ite_eq_left h, ite_eq_left h, mul_one]
  · rw [ite_eq_right h, ite_eq_right h, mul_zero]

/-- Equal laws give equal laws of functions. -/
theorem law_comp_eq (μ : FinProb Ω) (ν : FinProb Ω') (T : Ω → α) (T' : Ω' → α)
    (h : ∀ t, law μ T t = law ν T' t) (f : α → β) (b : β) :
    law μ (fun ω => f (T ω)) b = law ν (fun ω => f (T' ω)) b := by
  have e1 : law μ (fun ω => f (T ω)) b = ∑ t ∈ univ.image T ∪ univ.image T',
      law μ T t * (if f t = b then 1 else 0) := by
    rw [law_eq_sum_ind]
    exact sum_comp_of_sub μ T (fun t => if f t = b then 1 else 0) Finset.subset_union_left
  have e2 : law ν (fun ω => f (T' ω)) b = ∑ t ∈ univ.image T ∪ univ.image T',
      law ν T' t * (if f t = b then 1 else 0) := by
    rw [law_eq_sum_ind]
    exact sum_comp_of_sub ν T' (fun t => if f t = b then 1 else 0) Finset.subset_union_right
  rw [e1, e2]
  exact Finset.sum_congr rfl (fun t _ => by rw [h t])

theorem ent_eq_sum_of_sub (μ : FinProb Ω) (X : Ω → α) {S : Finset α}
    (hS : univ.image X ⊆ S) : ent μ X = ∑ a ∈ S, negMulLog (law μ X a) := by
  unfold ent
  exact Finset.sum_subset hS (fun a _ ha => by rw [law_eq_zero μ X ha, Real.negMulLog_zero])

/-- Entropy depends only on the law. -/
theorem ent_eq_of_law (μ : FinProb Ω) (ν : FinProb Ω') (X : Ω → α) (X' : Ω' → α)
    (h : ∀ a, law μ X a = law ν X' a) : ent μ X = ent ν X' := by
  rw [ent_eq_sum_of_sub μ X (Finset.subset_union_left (s₂ := univ.image X')),
    ent_eq_sum_of_sub ν X' (Finset.subset_union_right (s₁ := univ.image X))]
  exact Finset.sum_congr rfl (fun a _ => by rw [h a])

/-- Conditional mutual information depends only on the law of the triple. -/
theorem cmi_eq_of_law (μ : FinProb Ω) (ν : FinProb Ω') (X : Ω → α) (Y : Ω → β) (Z : Ω → γ)
    (X' : Ω' → α) (Y' : Ω' → β) (Z' : Ω' → γ)
    (h : ∀ t, law μ (fun ω => (X ω, Y ω, Z ω)) t = law ν (fun ω => (X' ω, Y' ω, Z' ω)) t) :
    cmi μ X Y Z = cmi ν X' Y' Z' := by
  have h1 : ent μ (fun ω => (X ω, Z ω)) = ent ν (fun ω => (X' ω, Z' ω)) :=
    ent_eq_of_law μ ν _ _ (law_comp_eq μ ν _ _ h (fun t => (t.1, t.2.2)))
  have h2 : ent μ Z = ent ν Z' :=
    ent_eq_of_law μ ν _ _ (law_comp_eq μ ν _ _ h (fun t => t.2.2))
  have h3 : ent μ (fun ω => (X ω, Y ω, Z ω)) = ent ν (fun ω => (X' ω, Y' ω, Z' ω)) :=
    ent_eq_of_law μ ν _ _ h
  have h4 : ent μ (fun ω => (Y ω, Z ω)) = ent ν (fun ω => (Y' ω, Z' ω)) :=
    ent_eq_of_law μ ν _ _ (law_comp_eq μ ν _ _ h (fun t => t.2))
  simp only [cmi, condEnt]
  rw [h1, h2, h3, h4]

end Law

section Bool

variable {Ω : Type*} [Fintype Ω]
variable {α β γ τ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq τ]

/-- `I(X;E|W) ≤ log 2` for a binary `E`. -/
theorem cmi_bool_le (μ : FinProb Ω) (X : Ω → α) (E : Ω → Bool) (W : Ω → τ) :
    cmi μ X E W ≤ log 2 := by
  have h1 : ent μ (fun ω => (X ω, W ω)) ≤ ent μ (fun ω => (X ω, E ω, W ω)) :=
    ent_comp_le μ (fun ω => (X ω, E ω, W ω)) (fun t => (t.1, t.2.2))
  have h2 : condEnt μ E W ≤ log (Fintype.card Bool) := condEnt_le_log_card μ E W
  simp only [Fintype.card_bool, Nat.cast_ofNat] at h2
  simp only [cmi, condEnt] at h2 ⊢
  linarith

/-- Adding a binary variable to the condition changes `I(X;Y|Z)` by at most `log 2`. -/
theorem cmi_cond_bool (μ : FinProb Ω) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) (E : Ω → Bool) :
    cmi μ X Y Z ≤ cmi μ X Y (fun ω => (Z ω, E ω)) + log 2 ∧
      cmi μ X Y (fun ω => (Z ω, E ω)) ≤ cmi μ X Y Z + log 2 := by
  have p1 := cmi_pair μ X Y E Z
  have p2 := cmi_pair μ X E Y Z
  have s1 : cmi μ X (fun ω => (Y ω, E ω)) Z = cmi μ X (fun ω => (E ω, Y ω)) Z :=
    cmi_congr_mid μ X _ _ Z Prod.swap Prod.swap (fun _ => rfl) (fun _ => rfl)
  have s2 : cmi μ X Y (fun ω => (E ω, Z ω)) = cmi μ X Y (fun ω => (Z ω, E ω)) :=
    cmi_congr_right μ X Y _ _ Prod.swap Prod.swap (fun _ => rfl) (fun _ => rfl)
  have b1 := cmi_bool_le μ X E Z
  have b2 := cmi_bool_le μ X E (fun ω => (Y ω, Z ω))
  have n1 := cmi_nonneg μ X E Z
  have n2 := cmi_nonneg μ X E (fun ω => (Y ω, Z ω))
  constructor <;> linarith

/-- The part on `{E = e}` of the pointwise sum `Σ μ(ω) log p(W, E)`. -/
def rsum (μ : FinProb Ω) (E : Ω → Bool) (e : Bool) (W : Ω → α) : ℝ :=
  ∑ ω, (if E ω = e then μ.w ω else 0) * log (law μ (fun ω => (W ω, E ω)) (W ω, e))

theorem ent_pair_bool (μ : FinProb Ω) (E : Ω → Bool) (W : Ω → α) :
    ent μ (fun ω => (W ω, E ω)) = -(rsum μ E true W + rsum μ E false W) := by
  rw [ent_eq_pointwise]
  unfold rsum
  rw [← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl (fun ω _ => ?_)
  cases h : E ω <;> simp

/-- `μ` conditioned on `{E = e}`. -/
def condP (μ : FinProb Ω) (E : Ω → Bool) (e : Bool) (hP : 0 < law μ E e) : FinProb Ω where
  w ω := (if E ω = e then μ.w ω else 0) / law μ E e
  nonneg ω := div_nonneg (InfoAux.ite_w_nonneg μ _ ω) hP.le
  sum_one := by
    rw [← Finset.sum_div]
    exact div_self hP.ne'

theorem law_condP (μ : FinProb Ω) (E : Ω → Bool) (e : Bool) (hP : 0 < law μ E e) (W : Ω → α)
    (a : α) : law (condP μ E e hP) W a = law μ (fun ω => (W ω, E ω)) (a, e) / law μ E e := by
  have key : ∀ ω, (if W ω = a then (condP μ E e hP).w ω else 0) =
      (if (W ω, E ω) = (a, e) then μ.w ω else 0) / law μ E e := by
    intro ω
    show (if W ω = a then (if E ω = e then μ.w ω else 0) / law μ E e else 0) = _
    by_cases h1 : W ω = a <;> by_cases h2 : E ω = e <;> simp [h1, h2]
  calc law (condP μ E e hP) W a
      = ∑ ω, (if (W ω, E ω) = (a, e) then μ.w ω else 0) / law μ E e :=
        Finset.sum_congr rfl (fun ω _ => key ω)
    _ = law μ (fun ω => (W ω, E ω)) (a, e) / law μ E e := by
        rw [← Finset.sum_div]
        rfl

theorem ent_condP (μ : FinProb Ω) (E : Ω → Bool) (e : Bool) (hP : 0 < law μ E e) (W : Ω → α) :
    law μ E e * ent (condP μ E e hP) W = -rsum μ E e W + law μ E e * log (law μ E e) := by
  have key : ∀ ω, law μ E e * ((condP μ E e hP).w ω * log (law (condP μ E e hP) W (W ω))) =
      (if E ω = e then μ.w ω else 0) * log (law μ (fun ω => (W ω, E ω)) (W ω, e)) -
        (if E ω = e then μ.w ω else 0) * log (law μ E e) := by
    intro ω
    rw [law_condP]
    show law μ E e * ((if E ω = e then μ.w ω else 0) / law μ E e *
      log (law μ (fun ω => (W ω, E ω)) (W ω, e) / law μ E e)) = _
    by_cases h2 : E ω = e
    · rw [ite_eq_left h2]
      rcases (μ.nonneg ω).eq_or_lt with h0 | hpos
      · rw [← h0]
        simp
      · have hL : 0 < law μ (fun ω => (W ω, E ω)) (W ω, e) := by
          have h3 := law_pos μ (fun ω => (W ω, E ω)) hpos
          rw [h2] at h3
          exact h3
        rw [Real.log_div hL.ne' hP.ne', ← mul_assoc, mul_div_cancel₀ _ hP.ne']
        ring
    · rw [ite_eq_right h2]
      simp
  rw [ent_eq_pointwise, mul_neg, Finset.mul_sum, Finset.sum_congr rfl (fun ω _ => key ω),
    Finset.sum_sub_distrib, ← Finset.sum_mul]
  unfold rsum
  have hs : ∑ ω, (if E ω = e then μ.w ω else 0) = law μ E e := rfl
  rw [hs]
  ring

/-- The part on `{E = e}` of `I(X;Y|Z,E)`. -/
def rcmi (μ : FinProb Ω) (E : Ω → Bool) (e : Bool) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) : ℝ :=
  -rsum μ E e (fun ω => (X ω, Z ω)) + rsum μ E e Z + rsum μ E e (fun ω => (X ω, Y ω, Z ω)) -
    rsum μ E e (fun ω => (Y ω, Z ω))

/-- `I(X;Y|Z,E)` splits over the values of `E`. -/
theorem cmi_split_bool (μ : FinProb Ω) (E : Ω → Bool) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    cmi μ X Y (fun ω => (Z ω, E ω)) = rcmi μ E true X Y Z + rcmi μ E false X Y Z := by
  have h1 : ent μ (fun ω => (X ω, Z ω, E ω)) = ent μ (fun ω => ((X ω, Z ω), E ω)) :=
    ent_congr μ _ _ (fun t => ((t.1, t.2.1), t.2.2)) (fun t => (t.1.1, t.1.2, t.2))
      (fun _ => rfl) (fun _ => rfl)
  have h3 : ent μ (fun ω => (X ω, Y ω, Z ω, E ω)) = ent μ (fun ω => ((X ω, Y ω, Z ω), E ω)) :=
    ent_congr μ _ _ (fun t => ((t.1, t.2.1, t.2.2.1), t.2.2.2))
      (fun t => (t.1.1, t.1.2.1, t.1.2.2, t.2)) (fun _ => rfl) (fun _ => rfl)
  have h4 : ent μ (fun ω => (Y ω, Z ω, E ω)) = ent μ (fun ω => ((Y ω, Z ω), E ω)) :=
    ent_congr μ _ _ (fun t => ((t.1, t.2.1), t.2.2)) (fun t => (t.1.1, t.1.2, t.2))
      (fun _ => rfl) (fun _ => rfl)
  have q1 := ent_pair_bool μ E (fun ω => (X ω, Z ω))
  have q2 := ent_pair_bool μ E Z
  have q3 := ent_pair_bool μ E (fun ω => (X ω, Y ω, Z ω))
  have q4 := ent_pair_bool μ E (fun ω => (Y ω, Z ω))
  simp only [cmi, condEnt, rcmi]
  linarith

theorem rcmi_eq (μ : FinProb Ω) (E : Ω → Bool) (e : Bool) (hP : 0 < law μ E e) (X : Ω → α)
    (Y : Ω → β) (Z : Ω → γ) : rcmi μ E e X Y Z = law μ E e * cmi (condP μ E e hP) X Y Z := by
  have h1 := ent_condP μ E e hP (fun ω => (X ω, Z ω))
  have h2 := ent_condP μ E e hP Z
  have h3 := ent_condP μ E e hP (fun ω => (X ω, Y ω, Z ω))
  have h4 := ent_condP μ E e hP (fun ω => (Y ω, Z ω))
  simp only [cmi, condEnt, rcmi]
  linear_combination -h1 + h2 + h3 - h4

theorem rsum_eq_zero (μ : FinProb Ω) (E : Ω → Bool) (e : Bool) (hP : law μ E e = 0)
    (W : Ω → α) : rsum μ E e W = 0 := by
  unfold rsum
  refine Finset.sum_eq_zero (fun ω _ => ?_)
  have hle : (if E ω = e then μ.w ω else 0) ≤ law μ E e :=
    Finset.single_le_sum (f := fun ω => if E ω = e then μ.w ω else 0)
      (fun ω _ => InfoAux.ite_w_nonneg μ _ ω) (Finset.mem_univ ω)
  have h0 : (if E ω = e then μ.w ω else 0) = 0 :=
    le_antisymm (hle.trans hP.le) (InfoAux.ite_w_nonneg μ _ ω)
  rw [h0, zero_mul]

theorem rcmi_eq_zero (μ : FinProb Ω) (E : Ω → Bool) (e : Bool) (hP : law μ E e = 0)
    (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) : rcmi μ E e X Y Z = 0 := by
  unfold rcmi
  simp only [rsum_eq_zero μ E e hP]
  ring

theorem rsum_congr (μ : FinProb Ω) (E : Ω → Bool) (e : Bool) (W W' : Ω → α)
    (h : ∀ ω, E ω = e → W ω = W' ω) : rsum μ E e W = rsum μ E e W' := by
  have hl : ∀ a, law μ (fun ω => (W ω, E ω)) (a, e) = law μ (fun ω => (W' ω, E ω)) (a, e) := by
    intro a
    unfold law
    refine Finset.sum_congr rfl (fun ω _ => ?_)
    by_cases h2 : E ω = e
    · simp only [h ω h2]
    · have n1 : ¬(W ω, E ω) = (a, e) := fun hh => h2 (congrArg Prod.snd hh)
      have n2 : ¬(W' ω, E ω) = (a, e) := fun hh => h2 (congrArg Prod.snd hh)
      rw [ite_eq_right n1, ite_eq_right n2]
  unfold rsum
  refine Finset.sum_congr rfl (fun ω _ => ?_)
  by_cases h2 : E ω = e
  · rw [hl, h ω h2]
  · rw [ite_eq_right h2, zero_mul, zero_mul]

theorem rcmi_congr (μ : FinProb Ω) (E : Ω → Bool) (e : Bool) (X X' : Ω → α) (Y Y' : Ω → β)
    (Z Z' : Ω → γ) (h : ∀ ω, E ω = e → X ω = X' ω ∧ Y ω = Y' ω ∧ Z ω = Z' ω) :
    rcmi μ E e X Y Z = rcmi μ E e X' Y' Z' := by
  have r1 := rsum_congr μ E e (fun ω => (X ω, Z ω)) (fun ω => (X' ω, Z' ω))
    (fun ω hω => congrArg₂ Prod.mk (h ω hω).1 (h ω hω).2.2)
  have r2 := rsum_congr μ E e Z Z' (fun ω hω => (h ω hω).2.2)
  have r3 := rsum_congr μ E e (fun ω => (X ω, Y ω, Z ω)) (fun ω => (X' ω, Y' ω, Z' ω))
    (fun ω hω => congrArg₂ Prod.mk (h ω hω).1 (congrArg₂ Prod.mk (h ω hω).2.1 (h ω hω).2.2))
  have r4 := rsum_congr μ E e (fun ω => (Y ω, Z ω)) (fun ω => (Y' ω, Z' ω))
    (fun ω hω => congrArg₂ Prod.mk (h ω hω).2.1 (h ω hω).2.2)
  unfold rcmi
  rw [r1, r2, r3, r4]

theorem rcmi_nonneg (μ : FinProb Ω) (E : Ω → Bool) (e : Bool) (X : Ω → α) (Y : Ω → β)
    (Z : Ω → γ) : 0 ≤ rcmi μ E e X Y Z := by
  rcases (law_nonneg μ E e).eq_or_lt with h0 | hP
  · rw [rcmi_eq_zero μ E e h0.symm]
  · rw [rcmi_eq μ E e hP]
    exact mul_nonneg hP.le (cmi_nonneg _ X Y Z)

theorem rcmi_le [Fintype α] (μ : FinProb Ω) (E : Ω → Bool) (e : Bool) (X : Ω → α) (Y : Ω → β)
    (Z : Ω → γ) : rcmi μ E e X Y Z ≤ law μ E e * log (Fintype.card α) := by
  rcases (law_nonneg μ E e).eq_or_lt with h0 | hP
  · rw [rcmi_eq_zero μ E e h0.symm, ← h0, zero_mul]
  · rw [rcmi_eq μ E e hP]
    refine mul_le_mul_of_nonneg_left ?_ hP.le
    have h1 := condEnt_le_log_card (condP μ E e hP) X Z
    have h2 := condEnt_nonneg (condP μ E e hP) X (fun ω => (Y ω, Z ω))
    unfold cmi
    linarith

/-- If two triples agree off `{E = true}`, their conditional mutual informations differ by at most
`P(E = true) log |α| + 2 log 2`. -/
theorem cmi_le_of_agree [Fintype α] (μ : FinProb Ω) (E : Ω → Bool) (X X' : Ω → α)
    (Y Y' : Ω → β) (Z Z' : Ω → γ)
    (h : ∀ ω, E ω = false → X ω = X' ω ∧ Y ω = Y' ω ∧ Z ω = Z' ω) :
    cmi μ X' Y' Z' ≤ cmi μ X Y Z + law μ E true * log (Fintype.card α) + 2 * log 2 := by
  have a1 := (cmi_cond_bool μ X' Y' Z' E).1
  have a2 := (cmi_cond_bool μ X Y Z E).2
  have s1 := cmi_split_bool μ E X' Y' Z'
  have s2 := cmi_split_bool μ E X Y Z
  have c0 := rcmi_congr μ E false X X' Y Y' Z Z' h
  have b1 := rcmi_le μ E true X' Y' Z'
  have b2 := rcmi_nonneg μ E true X Y Z
  linarith

end Bool

section Coupling

variable {τ : Type*} [DecidableEq τ] {Ω₁ Ω₂ : Type*} [Fintype Ω₁] [Fintype Ω₂]
  (μ : FinProb Ω₁) (ν : FinProb Ω₂) (T₁ : Ω₁ → τ) (T₂ : Ω₂ → τ)

/-- The values taken by `T₁` or `T₂`. -/
def cplSupp : Finset τ := univ.image T₁ ∪ univ.image T₂

/-- `min(p, q)` for the laws `p`, `q` of `T₁`, `T₂`. -/
def cplMin (v : τ) : ℝ := min (law μ T₁ v) (law ν T₂ v)

/-- The total-variation distance `1 − Σ min(p, q)`. -/
def cplTv : ℝ := 1 - ∑ v ∈ cplSupp T₁ T₂, cplMin μ ν T₁ T₂ v

/-- The weights of the maximal coupling. -/
def cplW (u v : τ) : ℝ := (if u = v then cplMin μ ν T₁ T₂ u else 0) +
  (law μ T₁ u - cplMin μ ν T₁ T₂ u) * (law ν T₂ v - cplMin μ ν T₁ T₂ v) / cplTv μ ν T₁ T₂

theorem cplSum_p : ∑ v ∈ cplSupp T₁ T₂, law μ T₁ v = 1 :=
  (Finset.sum_subset Finset.subset_union_left (fun _ _ hv => law_eq_zero μ T₁ hv)).symm.trans
    (sum_law μ T₁)

theorem cplSum_q : ∑ v ∈ cplSupp T₁ T₂, law ν T₂ v = 1 :=
  (Finset.sum_subset Finset.subset_union_right (fun _ _ hv => law_eq_zero ν T₂ hv)).symm.trans
    (sum_law ν T₂)

theorem cplMin_le_p (v : τ) : cplMin μ ν T₁ T₂ v ≤ law μ T₁ v := min_le_left _ _

theorem cplMin_le_q (v : τ) : cplMin μ ν T₁ T₂ v ≤ law ν T₂ v := min_le_right _ _

theorem cplMin_nonneg (v : τ) : 0 ≤ cplMin μ ν T₁ T₂ v :=
  le_min (law_nonneg _ _ _) (law_nonneg _ _ _)

theorem cplTv_eq_p :
    ∑ v ∈ cplSupp T₁ T₂, (law μ T₁ v - cplMin μ ν T₁ T₂ v) = cplTv μ ν T₁ T₂ := by
  unfold cplTv
  rw [Finset.sum_sub_distrib, cplSum_p]

theorem cplTv_eq_q :
    ∑ v ∈ cplSupp T₁ T₂, (law ν T₂ v - cplMin μ ν T₁ T₂ v) = cplTv μ ν T₁ T₂ := by
  unfold cplTv
  rw [Finset.sum_sub_distrib, cplSum_q]

theorem cplTv_nonneg : 0 ≤ cplTv μ ν T₁ T₂ := by
  rw [← cplTv_eq_p]
  exact Finset.sum_nonneg (fun v _ => sub_nonneg.2 (cplMin_le_p μ ν T₁ T₂ v))

theorem cplW_nonneg (u v : τ) : 0 ≤ cplW μ ν T₁ T₂ u v := by
  unfold cplW
  refine add_nonneg ?_ (div_nonneg (mul_nonneg (sub_nonneg.2 (cplMin_le_p μ ν T₁ T₂ u))
    (sub_nonneg.2 (cplMin_le_q μ ν T₁ T₂ v))) (cplTv_nonneg μ ν T₁ T₂))
  by_cases h : u = v
  · rw [ite_eq_left h]
    exact cplMin_nonneg μ ν T₁ T₂ u
  · rw [ite_eq_right h]

theorem cplMin_le_W (u : τ) : cplMin μ ν T₁ T₂ u ≤ cplW μ ν T₁ T₂ u u := by
  unfold cplW
  rw [ite_eq_left rfl]
  have := div_nonneg (mul_nonneg (sub_nonneg.2 (cplMin_le_p μ ν T₁ T₂ u))
    (sub_nonneg.2 (cplMin_le_q μ ν T₁ T₂ u))) (cplTv_nonneg μ ν T₁ T₂)
  linarith

theorem cplRow (u : τ) (hu : u ∈ cplSupp T₁ T₂) :
    ∑ v ∈ cplSupp T₁ T₂, cplW μ ν T₁ T₂ u v = law μ T₁ u := by
  have e1 : ∑ v ∈ cplSupp T₁ T₂, cplW μ ν T₁ T₂ u v = cplMin μ ν T₁ T₂ u +
      (law μ T₁ u - cplMin μ ν T₁ T₂ u) * cplTv μ ν T₁ T₂ / cplTv μ ν T₁ T₂ := by
    unfold cplW
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq, ite_eq_left hu, ← Finset.sum_div,
      ← Finset.mul_sum, cplTv_eq_q]
  rw [e1]
  rcases eq_or_ne (cplTv μ ν T₁ T₂) 0 with h0 | h0
  · have hz : law μ T₁ u - cplMin μ ν T₁ T₂ u = 0 := by
      have hs := cplTv_eq_p μ ν T₁ T₂
      rw [h0, Finset.sum_eq_zero_iff_of_nonneg
        (fun v _ => sub_nonneg.2 (cplMin_le_p μ ν T₁ T₂ v))] at hs
      exact hs u hu
    rw [hz, zero_mul, zero_div]
    linarith
  · rw [mul_div_cancel_right₀ _ h0]
    ring

theorem cplCol (v : τ) (hv : v ∈ cplSupp T₁ T₂) :
    ∑ u ∈ cplSupp T₁ T₂, cplW μ ν T₁ T₂ u v = law ν T₂ v := by
  have e1 : ∑ u ∈ cplSupp T₁ T₂, cplW μ ν T₁ T₂ u v = cplMin μ ν T₁ T₂ v +
      cplTv μ ν T₁ T₂ * (law ν T₂ v - cplMin μ ν T₁ T₂ v) / cplTv μ ν T₁ T₂ := by
    unfold cplW
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq' (cplSupp T₁ T₂) v (cplMin μ ν T₁ T₂),
      ite_eq_left hv, ← Finset.sum_div, ← Finset.sum_mul, cplTv_eq_p]
  rw [e1]
  rcases eq_or_ne (cplTv μ ν T₁ T₂) 0 with h0 | h0
  · have hz : law ν T₂ v - cplMin μ ν T₁ T₂ v = 0 := by
      have hs := cplTv_eq_q μ ν T₁ T₂
      rw [h0, Finset.sum_eq_zero_iff_of_nonneg
        (fun u _ => sub_nonneg.2 (cplMin_le_q μ ν T₁ T₂ u))] at hs
      exact hs v hv
    rw [hz, mul_zero, zero_div]
    linarith
  · rw [mul_div_cancel_left₀ _ h0]
    ring

theorem cplW_sum : ∑ u ∈ cplSupp T₁ T₂, ∑ v ∈ cplSupp T₁ T₂, cplW μ ν T₁ T₂ u v = 1 :=
  (Finset.sum_congr rfl (fun u hu => cplRow μ ν T₁ T₂ u hu)).trans (cplSum_p μ T₁ T₂)

theorem cpl_off_diag : ∑ u ∈ cplSupp T₁ T₂, ∑ v ∈ cplSupp T₁ T₂,
    (if decide (u ≠ v) = true then cplW μ ν T₁ T₂ u v else 0) ≤ cplTv μ ν T₁ T₂ := by
  have hpt : ∀ u v, (if decide (u ≠ v) = true then cplW μ ν T₁ T₂ u v else 0) ≤
      cplW μ ν T₁ T₂ u v - (if u = v then cplMin μ ν T₁ T₂ u else 0) := by
    intro u v
    by_cases h : u = v
    · rw [← h]
      have h1 : (if decide (u ≠ u) = true then cplW μ ν T₁ T₂ u u else 0) = 0 := by simp
      rw [h1, ite_eq_left rfl]
      linarith [cplMin_le_W μ ν T₁ T₂ u]
    · simp [h]
  calc _ ≤ ∑ u ∈ cplSupp T₁ T₂, ∑ v ∈ cplSupp T₁ T₂,
        (cplW μ ν T₁ T₂ u v - (if u = v then cplMin μ ν T₁ T₂ u else 0)) :=
        Finset.sum_le_sum (fun u _ => Finset.sum_le_sum (fun v _ => hpt u v))
    _ = ∑ u ∈ cplSupp T₁ T₂, (law μ T₁ u - cplMin μ ν T₁ T₂ u) := by
        refine Finset.sum_congr rfl (fun u hu => ?_)
        rw [Finset.sum_sub_distrib, cplRow μ ν T₁ T₂ u hu, Finset.sum_ite_eq, ite_eq_left hu]
    _ = cplTv μ ν T₁ T₂ := cplTv_eq_p μ ν T₁ T₂

/-- The maximal coupling of the laws of `T₁` and `T₂`, on pairs of values. -/
def cpl : FinProb ↥(cplSupp T₁ T₂ ×ˢ cplSupp T₁ T₂) where
  w z := cplW μ ν T₁ T₂ z.1.1 z.1.2
  nonneg z := cplW_nonneg μ ν T₁ T₂ _ _
  sum_one := by
    rw [Finset.sum_coe_sort (s := cplSupp T₁ T₂ ×ˢ cplSupp T₁ T₂)
      (f := fun x => cplW μ ν T₁ T₂ x.1 x.2), Finset.sum_product]
    exact cplW_sum μ ν T₁ T₂

theorem law_cpl_fst (t : τ) : law (cpl μ ν T₁ T₂) (fun z => z.1.1) t = law μ T₁ t := by
  have e2 : ∀ u ∈ cplSupp T₁ T₂, (∑ v ∈ cplSupp T₁ T₂,
      if u = t then cplW μ ν T₁ T₂ u v else 0) = if u = t then law μ T₁ u else 0 := by
    intro u hu
    by_cases h : u = t
    · rw [ite_eq_left h, ← cplRow μ ν T₁ T₂ u hu]
      exact Finset.sum_congr rfl (fun v _ => ite_eq_left h)
    · rw [ite_eq_right h]
      exact Finset.sum_eq_zero (fun v _ => ite_eq_right h)
  calc law (cpl μ ν T₁ T₂) (fun z => z.1.1) t
      = ∑ x ∈ cplSupp T₁ T₂ ×ˢ cplSupp T₁ T₂, if x.1 = t then cplW μ ν T₁ T₂ x.1 x.2 else 0 :=
        Finset.sum_coe_sort (s := cplSupp T₁ T₂ ×ˢ cplSupp T₁ T₂)
          (f := fun x => if x.1 = t then cplW μ ν T₁ T₂ x.1 x.2 else 0)
    _ = ∑ u ∈ cplSupp T₁ T₂, ∑ v ∈ cplSupp T₁ T₂, if u = t then cplW μ ν T₁ T₂ u v else 0 :=
        Finset.sum_product _ _ _
    _ = ∑ u ∈ cplSupp T₁ T₂, if u = t then law μ T₁ u else 0 := Finset.sum_congr rfl e2
    _ = law μ T₁ t := by
        rw [Finset.sum_ite_eq']
        by_cases ht : t ∈ cplSupp T₁ T₂
        · rw [ite_eq_left ht]
        · rw [ite_eq_right ht]
          exact (law_eq_zero μ T₁ (fun h => ht (Finset.mem_union_left _ h))).symm

theorem law_cpl_snd (t : τ) : law (cpl μ ν T₁ T₂) (fun z => z.1.2) t = law ν T₂ t := by
  have e2 : ∀ v ∈ cplSupp T₁ T₂, (∑ u ∈ cplSupp T₁ T₂,
      if v = t then cplW μ ν T₁ T₂ u v else 0) = if v = t then law ν T₂ v else 0 := by
    intro v hv
    by_cases h : v = t
    · rw [ite_eq_left h, ← cplCol μ ν T₁ T₂ v hv]
      exact Finset.sum_congr rfl (fun u _ => ite_eq_left h)
    · rw [ite_eq_right h]
      exact Finset.sum_eq_zero (fun u _ => ite_eq_right h)
  calc law (cpl μ ν T₁ T₂) (fun z => z.1.2) t
      = ∑ x ∈ cplSupp T₁ T₂ ×ˢ cplSupp T₁ T₂, if x.2 = t then cplW μ ν T₁ T₂ x.1 x.2 else 0 :=
        Finset.sum_coe_sort (s := cplSupp T₁ T₂ ×ˢ cplSupp T₁ T₂)
          (f := fun x => if x.2 = t then cplW μ ν T₁ T₂ x.1 x.2 else 0)
    _ = ∑ u ∈ cplSupp T₁ T₂, ∑ v ∈ cplSupp T₁ T₂, if v = t then cplW μ ν T₁ T₂ u v else 0 :=
        Finset.sum_product _ _ _
    _ = ∑ v ∈ cplSupp T₁ T₂, ∑ u ∈ cplSupp T₁ T₂, if v = t then cplW μ ν T₁ T₂ u v else 0 :=
        Finset.sum_comm
    _ = ∑ v ∈ cplSupp T₁ T₂, if v = t then law ν T₂ v else 0 := Finset.sum_congr rfl e2
    _ = law ν T₂ t := by
        rw [Finset.sum_ite_eq']
        by_cases ht : t ∈ cplSupp T₁ T₂
        · rw [ite_eq_left ht]
        · rw [ite_eq_right ht]
          exact (law_eq_zero ν T₂ (fun h => ht (Finset.mem_union_right _ h))).symm

theorem law_cpl_ne :
    law (cpl μ ν T₁ T₂) (fun z => decide (z.1.1 ≠ z.1.2)) true ≤ cplTv μ ν T₁ T₂ := by
  calc law (cpl μ ν T₁ T₂) (fun z => decide (z.1.1 ≠ z.1.2)) true
      = ∑ x ∈ cplSupp T₁ T₂ ×ˢ cplSupp T₁ T₂,
          if decide (x.1 ≠ x.2) = true then cplW μ ν T₁ T₂ x.1 x.2 else 0 :=
        Finset.sum_coe_sort (s := cplSupp T₁ T₂ ×ˢ cplSupp T₁ T₂)
          (f := fun x => if decide (x.1 ≠ x.2) = true then cplW μ ν T₁ T₂ x.1 x.2 else 0)
    _ = ∑ u ∈ cplSupp T₁ T₂, ∑ v ∈ cplSupp T₁ T₂,
          if decide (u ≠ v) = true then cplW μ ν T₁ T₂ u v else 0 :=
        Finset.sum_product _ _ _
    _ ≤ cplTv μ ν T₁ T₂ := cpl_off_diag μ ν T₁ T₂

/-- The test "is `p > q` here?" bounds the total-variation distance. -/
theorem cplTv_le {δ : ℝ}
    (h : |(∑ ω, μ.w ω * if decide (law ν T₂ (T₁ ω) < law μ T₁ (T₁ ω)) then 1 else 0) -
      ∑ ω, ν.w ω * if decide (law ν T₂ (T₂ ω) < law μ T₁ (T₂ ω)) then 1 else 0| ≤ δ) :
    cplTv μ ν T₁ T₂ ≤ δ := by
  have e1 := sum_comp_of_sub μ T₁
    (fun v => if decide (law ν T₂ v < law μ T₁ v) then 1 else 0)
    (S := cplSupp T₁ T₂) Finset.subset_union_left
  have e2 := sum_comp_of_sub ν T₂
    (fun v => if decide (law ν T₂ v < law μ T₁ v) then 1 else 0)
    (S := cplSupp T₁ T₂) Finset.subset_union_right
  have e3 : cplTv μ ν T₁ T₂ = ∑ v ∈ cplSupp T₁ T₂,
      law μ T₁ v * (if decide (law ν T₂ v < law μ T₁ v) then 1 else 0) -
      ∑ v ∈ cplSupp T₁ T₂, law ν T₂ v * (if decide (law ν T₂ v < law μ T₁ v) then 1 else 0) := by
    rw [← Finset.sum_sub_distrib, ← cplTv_eq_p]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    unfold cplMin
    by_cases hv : law ν T₂ v < law μ T₁ v
    · rw [ite_eq_left (decide_eq_true hv), min_eq_right hv.le]
      ring
    · rw [ite_eq_right (fun h' => hv (of_decide_eq_true h')), min_eq_left (not_lt.1 hv)]
      ring
  have h4 := le_abs_self
    ((∑ ω, μ.w ω * if decide (law ν T₂ (T₁ ω) < law μ T₁ (T₁ ω)) then 1 else 0) -
      ∑ ω, ν.w ω * if decide (law ν T₂ (T₂ ω) < law μ T₁ (T₂ ω)) then 1 else 0)
  linarith

end Coupling

/-- The theorem for triples given as single variables `T₁`, `T₂`. -/
theorem cmi_le_of_tests_aux {Ω₁ Ω₂ α β γ : Type*} [Fintype Ω₁] [Fintype Ω₂] [Fintype α]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ] (μ : FinProb Ω₁) (ν : FinProb Ω₂)
    (T₁ : Ω₁ → α × β × γ) (T₂ : Ω₂ → α × β × γ) {δ : ℝ}
    (h : |(∑ ω, μ.w ω * if decide (law ν T₂ (T₁ ω) < law μ T₁ (T₁ ω)) then 1 else 0) -
      ∑ ω, ν.w ω * if decide (law ν T₂ (T₂ ω) < law μ T₁ (T₂ ω)) then 1 else 0| ≤ δ) :
    cmi ν (fun ω => (T₂ ω).1) (fun ω => (T₂ ω).2.1) (fun ω => (T₂ ω).2.2) ≤
      cmi μ (fun ω => (T₁ ω).1) (fun ω => (T₁ ω).2.1) (fun ω => (T₁ ω).2.2) +
        δ * log (Fintype.card α) + 2 * log 2 := by
  have hlog : 0 ≤ log (Fintype.card α) :=
    (condEnt_nonneg ν (fun ω => (T₂ ω).1) (fun ω => (T₂ ω).2.2)).trans
      (condEnt_le_log_card _ _ _)
  have hP : law (cpl μ ν T₁ T₂) (fun z => decide (z.1.1 ≠ z.1.2)) true ≤ δ :=
    (law_cpl_ne μ ν T₁ T₂).trans (cplTv_le μ ν T₁ T₂ h)
  have e1 : cmi μ (fun ω => (T₁ ω).1) (fun ω => (T₁ ω).2.1) (fun ω => (T₁ ω).2.2) =
      cmi (cpl μ ν T₁ T₂) (fun z => z.1.1.1) (fun z => z.1.1.2.1) (fun z => z.1.1.2.2) :=
    cmi_eq_of_law _ _ _ _ _ _ _ _ (fun t => (law_cpl_fst μ ν T₁ T₂ t).symm)
  have e2 : cmi ν (fun ω => (T₂ ω).1) (fun ω => (T₂ ω).2.1) (fun ω => (T₂ ω).2.2) =
      cmi (cpl μ ν T₁ T₂) (fun z => z.1.2.1) (fun z => z.1.2.2.1) (fun z => z.1.2.2.2) :=
    cmi_eq_of_law _ _ _ _ _ _ _ _ (fun t => (law_cpl_snd μ ν T₁ T₂ t).symm)
  have hm := cmi_le_of_agree (cpl μ ν T₁ T₂) (fun z => decide (z.1.1 ≠ z.1.2))
    (fun z => z.1.1.1) (fun z => z.1.2.1) (fun z => z.1.1.2.1) (fun z => z.1.2.2.1)
    (fun z => z.1.1.2.2) (fun z => z.1.2.2.2) (fun z hz => by
      have heq : z.1.1 = z.1.2 := not_not.1 (of_decide_eq_false hz)
      exact ⟨congrArg Prod.fst heq, congrArg (fun t => t.2.1) heq,
        congrArg (fun t => t.2.2) heq⟩)
  have hmul := mul_le_mul_of_nonneg_right hP hlog
  rw [e1, e2]
  linarith

end FormContAux

theorem cmi_le_of_tests {Ω₁ Ω₂ α β γ : Type*} [Fintype Ω₁] [Fintype Ω₂] [Fintype α]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (μ : FinProb Ω₁) (ν : FinProb Ω₂) (X₁ : Ω₁ → α) (Y₁ : Ω₁ → β) (C₁ : Ω₁ → γ)
    (X₂ : Ω₂ → α) (Y₂ : Ω₂ → β) (C₂ : Ω₂ → γ) {δ : ℝ}
    (h : ∀ g : α → β → γ → Bool,
      |(∑ ω, μ.w ω * if g (X₁ ω) (Y₁ ω) (C₁ ω) then 1 else 0) -
        ∑ ω, ν.w ω * if g (X₂ ω) (Y₂ ω) (C₂ ω) then 1 else 0| ≤ δ) :
    cmi ν X₂ Y₂ C₂ ≤ cmi μ X₁ Y₁ C₁ + δ * Real.log (Fintype.card α) + 2 * Real.log 2 := by
  exact FormContAux.cmi_le_of_tests_aux μ ν (fun ω => (X₁ ω, Y₁ ω, C₁ ω))
    (fun ω => (X₂ ω, Y₂ ω, C₂ ω))
    (h fun a b c => decide (law ν (fun ω => (X₂ ω, Y₂ ω, C₂ ω)) (a, b, c) <
      law μ (fun ω => (X₁ ω, Y₁ ω, C₁ ω)) (a, b, c)))

end E18
