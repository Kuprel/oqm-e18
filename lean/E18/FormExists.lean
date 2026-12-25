module

public import E18.Defs

/-!
# Every distribution can be formed

From a key of `y N` bits, Alice samples `N` copies of `(X, Y)` with her private randomness, keeps
the samples of `X` and sends the samples of `Y` to Bob encrypted with the key as a one-time pad
over `Fin (2 ^ (y N))`. The message is uniform and independent of the samples, so Eve simulates it
from nothing, and the outputs and the record have exactly the law of the ideal. So `P` can be
formed at `y` bits per sample (`formable_card`), and `formationCost P` is an infimum over a nonempty
set.
-/

open Filter MeasureTheory

universe u

@[expose] public noncomputable section
namespace E18

namespace FormExistsAux

/-- The finite measure with weight `w p` at each point `p`. -/
def wm {α : Type*} [Fintype α] [MeasurableSpace α] (w : α → ℝ) : Measure α :=
  ∑ p, ENNReal.ofReal (w p) • Measure.dirac p

theorem wm_prob {α : Type*} [Fintype α] [MeasurableSpace α] (w : α → ℝ) (hw0 : ∀ p, 0 ≤ w p)
    (hw1 : ∑ p, w p = 1) : IsProbabilityMeasure (wm w) := by
  constructor
  simp only [wm, FunLike.coe_sum, Finset.sum_apply, smul_apply,
    Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun p _ => hw0 p), hw1, ENNReal.ofReal_one]

theorem integral_wm {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (w : α → ℝ) (hw0 : ∀ p, 0 ≤ w p) (f : α → ℝ) :
    ∫ p, f p ∂(wm w) = ∑ p, w p * f p := by
  unfold wm
  rw [integral_finsetSum_measure (fun p _ =>
    (Integrable.of_finite (μ := Measure.dirac p)).smul_measure ENNReal.ofReal_ne_top)]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hw0 p), smul_eq_mul]

/-- A sum over functions on `Fin N` of products is the product of the sums. -/
theorem sum_pi_prod {N C : ℕ} (f : Fin N → Fin C → ℝ) :
    ∑ e : Fin N → Fin C, ∏ r, f r (e r) = ∏ r, ∑ c, f r c :=
  (Fintype.prod_sum f).symm

theorem discrete_ulift {α : Type*} [MeasurableSpace α] [DiscreteMeasurableSpace α] :
    DiscreteMeasurableSpace (ULift.{u} α) :=
  ⟨fun s => MeasurableSet.of_discrete (s := ULift.up ⁻¹' s)⟩

theorem record_one {x y N K : ℕ} (D : FormProtocol.{u} x y N K) (k : Fin K) (a : D.ΩA)
    (b : D.ΩB) : D.record k a b 1 = [D.sayA k a []] := by
  simp [FormProtocol.record]

theorem sum_ulift {α : Type*} [Fintype α] (F : ULift.{u} α → ℝ) :
    ∑ p, F p = ∑ q, F (ULift.up q) :=
  (Equiv.sum_comp Equiv.ulift.symm F).symm

/-- The one-time pad: shifting the key by `enc t` permutes it. -/
theorem otp_sum {A B : Type*} [Fintype A] [Fintype B] {K : ℕ} [NeZero K] (W : A → B → ℝ)
    (G : A → B → Fin K → ℝ) (enc : B → Fin K) :
    (∑ k, ∑ s, ∑ t, W s t * G s t (enc t + k)) / K = ∑ c, 1 / K * ∑ s, ∑ t, W s t * G s t c := by
  have key : ∀ s t, ∑ k, G s t (enc t + k) = ∑ c, G s t c := fun s t =>
    Equiv.sum_comp (Equiv.addLeft (enc t)) (G s t)
  have h1 : ∑ k, ∑ s, ∑ t, W s t * G s t (enc t + k) = ∑ s, ∑ t, W s t * ∑ c, G s t c := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← Finset.mul_sum, key]
  have h2 : ∑ c, ∑ s, ∑ t, W s t * G s t c = ∑ s, ∑ t, W s t * ∑ c, G s t c := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← Finset.mul_sum]
  rw [h1, ← Finset.mul_sum, h2]
  ring

end FormExistsAux

open FormExistsAux in
/-- The one-time-pad protocol: its means are exactly those of the ideal. -/
theorem form_exact {x y z : ℕ} (P : Fin x → Fin y → Fin z → ℝ) (hP0 : ∀ s t e, 0 ≤ P s t e)
    (hP1 : ∑ s, ∑ t, ∑ e, P s t e = 1) (N K : ℕ) [NeZero K] (hK : y ^ N ≤ K) :
    ∃ (D : FormProtocol.{u} x y N K) (E : Simulator.{u} z N D.size),
      ∀ g, D.mean g = E.mean P g := by
  have hy : 0 < y := by
    rcases Nat.eq_zero_or_pos y with rfl | hy
    · simp at hP1
    · exact hy
  let Q : Fin x → Fin y → ℝ := fun a b => ∑ c, P a b c
  have hQ0 : ∀ a b, 0 ≤ Q a b := fun a b => Finset.sum_nonneg fun c _ => hP0 a b c
  let W : (Fin N → Fin x) → (Fin N → Fin y) → ℝ := fun s t => ∏ r, Q (s r) (t r)
  have hW0 : ∀ s t, 0 ≤ W s t := fun s t => Finset.prod_nonneg fun r _ => hQ0 _ _
  have hW1 : ∑ s, ∑ t, W s t = 1 := by
    have h1 : ∀ s : Fin N → Fin x, ∑ t, W s t = ∏ r, ∑ b, Q (s r) b := fun s =>
      sum_pi_prod (fun r b => Q (s r) b)
    rw [Finset.sum_congr rfl fun s _ => h1 s, sum_pi_prod (fun _ a => ∑ b, Q a b)]
    simp only [Q, hP1, Finset.prod_const_one]
  have hWe : ∀ s t, ∑ e : Fin N → Fin z, ∏ r, P (s r) (t r) (e r) = W s t := fun s t =>
    sum_pi_prod (fun r c => P (s r) (t r) c)
  obtain ⟨enc⟩ : Nonempty ((Fin N → Fin y) ↪ Fin K) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hK)
  have : Nonempty (Fin N → Fin y) := ⟨fun _ => ⟨0, hy⟩⟩
  have hdec : ∀ t, Function.invFun enc (enc t) = t := Function.leftInverse_invFun enc.injective
  have : DiscreteMeasurableSpace (ULift.{u} ((Fin N → Fin x) × (Fin N → Fin y))) :=
    discrete_ulift
  have : DiscreteMeasurableSpace (ULift.{u} (Fin K)) := discrete_ulift
  let wA : ULift.{u} ((Fin N → Fin x) × (Fin N → Fin y)) → ℝ := fun p => W p.down.1 p.down.2
  have hwA0 : ∀ p, 0 ≤ wA p := fun p => hW0 _ _
  have hsumA : ∀ F : (Fin N → Fin x) → (Fin N → Fin y) → ℝ,
      ∑ p : ULift.{u} ((Fin N → Fin x) × (Fin N → Fin y)), F p.down.1 p.down.2 =
        ∑ s, ∑ t, F s t := fun F => by
    rw [← Fintype.sum_prod_type']
    exact Equiv.sum_comp Equiv.ulift (fun q : (Fin N → Fin x) × (Fin N → Fin y) => F q.1 q.2)
  have : IsProbabilityMeasure (wm wA) := wm_prob wA hwA0 (by rw [hsumA W]; exact hW1)
  have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne K)
  let wE : ULift.{u} (Fin K) → ℝ := fun _ => 1 / K
  have hwE0 : ∀ c, 0 ≤ wE c := fun _ => by positivity
  have : IsProbabilityMeasure (wm wE) := wm_prob wE hwE0 (by
    simp only [wE, Finset.sum_const, Finset.card_univ, Fintype.card_ulift, Fintype.card_fin,
      nsmul_eq_mul]
    field_simp)
  refine ⟨{ ΩA := ULift.{u} ((Fin N → Fin x) × (Fin N → Fin y))
            ΩB := PUnit.{u+1}
            μA := wm wA
            μB := Measure.dirac PUnit.unit
            size := K
            rounds := 1
            sayA := fun k a _ => enc a.down.2 + k
            sayB := fun k _ _ => k
            outA := fun _ a _ => a.down.1
            outB := fun k _ h => Function.invFun enc (h.headD k - k)
            sayA_meas := fun _ _ => Measurable.of_discrete
            sayB_meas := fun _ _ => measurable_const
            outA_meas := fun _ _ => Measurable.of_discrete
            outB_meas := fun _ _ => measurable_const },
          { ΩE := ULift.{u} (Fin K)
            μE := wm wE
            sim := fun _ ω => [ω.down]
            sim_meas := fun _ _ => MeasurableSet.of_discrete }, fun g => ?_⟩
  unfold FormProtocol.mean Simulator.mean
  dsimp only
  simp only [record_one, List.headD_cons, add_sub_cancel_right, hdec, integral_dirac,
    integral_wm wA hwA0, integral_wm wE hwE0, sum_ulift, Fintype.sum_prod_type, wA, wE,
    ← Finset.sum_mul, hWe]
  exact otp_sum W (fun s t c => g s t [c]) enc

theorem formable_card {x y z : ℕ} (P : Fin x → Fin y → Fin z → ℝ) (hP0 : ∀ s t e, 0 ≤ P s t e)
    (hP1 : ∑ s, ∑ t, ∑ e, P s t e = 1) : formable.{u} P y := by
  intro ε hε
  refine Eventually.of_forall fun N => ?_
  have hfl : ⌊(y : ℝ) * N⌋₊ = y * N := by
    rw [← Nat.cast_mul, Nat.floor_natCast]
  have hK : y ^ N ≤ 2 ^ ⌊(y : ℝ) * N⌋₊ := by
    rw [hfl, pow_mul]
    exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le N
  obtain ⟨D, E, h⟩ := form_exact.{u} P hP0 hP1 N (2 ^ ⌊(y : ℝ) * N⌋₊) hK
  refine ⟨D, E, fun g => ?_⟩
  rw [h, sub_self, abs_zero]
  exact hε.le

end E18
