module

public import E18.FormFin
public import E18.Reduce

/-!
# Formation protocols and simulators reduce to finite laws

* A `FormProtocol` may draw its private randomness from any probability space. As in `Reduce`,
  everything a party does is fixed by its *profile*: for each key and each record of length at
  most `R`, its next message and its output. The `FormDisc` that plays the laws of the two profiles
  as coins (`toFormDisc`) has the same means (`mean_toFormDisc`).
* For a `Simulator`, the record it outputs, cut to a vector of length `R` by `trunc`, is a
  finite-valued function of Eve's randomness; its law is a channel `W` from Eve's symbols to a
  finite set, and every mean of a function of the cut record is a mean against `W`
  (`Simulator.exists_channel`).
-/

open MeasureTheory

universe u

@[expose] public noncomputable section
namespace E18
namespace FormAux

open ReduceAux

variable {x y N K : ℕ}

/-- A profile: for each key and each record of length at most `R`, the next message and the
output. -/
abbrev FProf (K N x S R : ℕ) : Type :=
  Fin K → (m : Fin (R + 1)) → (Fin m → Fin S) → Fin S × (Fin N → Fin x)

/-- What a profile does on a record (records longer than `R` do not occur). -/
def fact {K N x S R : ℕ} (c : FProf K N x S R) (k : Fin K) (h : List (Fin S)) :
    Fin S × (Fin N → Fin x) :=
  if hk : h.length < R + 1 then c k ⟨h.length, hk⟩ h.get else c k ⟨0, R.succ_pos⟩ Fin.elim0

/-- Alice's profile when her randomness is `a`. -/
def fprofA (D : FormProtocol.{u} x y N K) (a : D.ΩA) : FProf K N x D.size D.rounds :=
  fun k _ v => (D.sayA k a (List.ofFn v), D.outA k a (List.ofFn v))

/-- Bob's profile when his randomness is `b`. -/
def fprofB (D : FormProtocol.{u} x y N K) (b : D.ΩB) : FProf K N y D.size D.rounds :=
  fun k _ v => (D.sayB k b (List.ofFn v), D.outB k b (List.ofFn v))

theorem fprofA_meas (D : FormProtocol.{u} x y N K) : Measurable (fprofA D) :=
  measurable_pi_iff.2 fun k => measurable_pi_iff.2 fun _ => measurable_pi_iff.2 fun v =>
    (D.sayA_meas k (List.ofFn v)).prodMk (D.outA_meas k (List.ofFn v))

theorem fprofB_meas (D : FormProtocol.{u} x y N K) : Measurable (fprofB D) :=
  measurable_pi_iff.2 fun k => measurable_pi_iff.2 fun _ => measurable_pi_iff.2 fun v =>
    (D.sayB_meas k (List.ofFn v)).prodMk (D.outB_meas k (List.ofFn v))

theorem fact_fprofA (D : FormProtocol.{u} x y N K) (a : D.ΩA) (k : Fin K)
    (h : List (Fin D.size)) (hh : h.length ≤ D.rounds) :
    fact (fprofA D a) k h = (D.sayA k a h, D.outA k a h) := by
  unfold fact
  simp only [Nat.lt_succ_of_le hh, ↓reduceDIte]
  show (D.sayA k a (List.ofFn h.get), D.outA k a (List.ofFn h.get)) = _
  rw [List.ofFn_get]

theorem fact_fprofB (D : FormProtocol.{u} x y N K) (b : D.ΩB) (k : Fin K)
    (h : List (Fin D.size)) (hh : h.length ≤ D.rounds) :
    fact (fprofB D b) k h = (D.sayB k b h, D.outB k b h) := by
  unfold fact
  simp only [Nat.lt_succ_of_le hh, ↓reduceDIte]
  show (D.sayB k b (List.ofFn h.get), D.outB k b (List.ofFn h.get)) = _
  rw [List.ofFn_get]

/-- The law of Alice's profile. -/
abbrev flawA (D : FormProtocol.{u} x y N K) : Measure (FProf K N x D.size D.rounds) :=
  D.μA.map (fprofA D)

/-- The law of Bob's profile. -/
abbrev flawB (D : FormProtocol.{u} x y N K) : Measure (FProf K N y D.size D.rounds) :=
  D.μB.map (fprofB D)

/-- Alice's profiles, numbered. -/
def feA (D : FormProtocol.{u} x y N K) :
    FProf K N x D.size D.rounds ≃ Fin (Fintype.card (FProf K N x D.size D.rounds)) :=
  Fintype.equivFin _

/-- Bob's profiles, numbered. -/
def feB (D : FormProtocol.{u} x y N K) :
    FProf K N y D.size D.rounds ≃ Fin (Fintype.card (FProf K N y D.size D.rounds)) :=
  Fintype.equivFin _

theorem sum_flawA (D : FormProtocol.{u} x y N K) : ∑ c, (flawA D).real {c} = 1 := by
  rw [sum_measureReal_singleton, Finset.coe_univ, probReal_univ]

theorem sum_flawB (D : FormProtocol.{u} x y N K) : ∑ c, (flawB D).real {c} = 1 := by
  rw [sum_measureReal_singleton, Finset.coe_univ, probReal_univ]

end FormAux

open FormAux

/-- The formation discussion that plays the laws of the two profiles as coins. -/
abbrev toFormDisc {x y N K : ℕ} (D : FormProtocol.{u} x y N K) : FormDisc x y N K where
  coinsA := Fintype.card (FProf K N x D.size D.rounds)
  coinsB := Fintype.card (FProf K N y D.size D.rounds)
  size := D.size
  rounds := D.rounds
  wA i := (flawA D).real {(feA D).symm i}
  wB j := (flawB D).real {(feB D).symm j}
  wA_nonneg _ := measureReal_nonneg
  wB_nonneg _ := measureReal_nonneg
  wA_sum := by rw [Equiv.sum_comp (feA D).symm fun c => (flawA D).real {c}, sum_flawA]
  wB_sum := by rw [Equiv.sum_comp (feB D).symm fun c => (flawB D).real {c}, sum_flawB]
  sayA k i h := (fact ((feA D).symm i) k h).1
  sayB k j h := (fact ((feB D).symm j) k h).1
  outA k i h := (fact ((feA D).symm i) k h).2
  outB k j h := (fact ((feB D).symm j) k h).2

namespace FormAux

variable {x y N K : ℕ}

theorem record_length (D : FormProtocol.{u} x y N K) (k : Fin K) (a : D.ΩA) (b : D.ΩB) (m : ℕ) :
    (D.record k a b m).length = m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [FormProtocol.record, ih]

theorem disc_record_length (D : FormDisc x y N K) (k : Fin K) (i : Fin D.coinsA)
    (j : Fin D.coinsB) (m : ℕ) : (D.record k i j m).length = m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [FormDisc.record, ih]

/-- The formation discussion, on the profiles of `a` and `b`, produces the record of the
protocol. -/
theorem record_toFormDisc (D : FormProtocol.{u} x y N K) (k : Fin K) (a : D.ΩA) (b : D.ΩB)
    (m : ℕ) (hm : m ≤ D.rounds) :
    (toFormDisc D).record k (feA D (fprofA D a)) (feB D (fprofB D b)) m = D.record k a b m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have hl : (D.record k a b m).length ≤ D.rounds := by
      rw [record_length]
      omega
    simp only [FormDisc.record, FormProtocol.record, ih (by omega)]
    simp only [Equiv.symm_apply_apply, fact_fprofA D a k _ hl, fact_fprofB D b k _ hl]

end FormAux

/-- A formation protocol and the formation discussion that plays the laws of its profiles have the
same means. -/
theorem mean_toFormDisc {x y N K : ℕ} (D : FormProtocol.{u} x y N K)
    (g : (Fin N → Fin x) → (Fin N → Fin y) → List (Fin D.size) → ℝ) :
    (toFormDisc D).mean g = D.mean g := by
  let Ψ : Fin K → FProf K N x D.size D.rounds → FProf K N y D.size D.rounds → ℝ := fun k c d =>
    let h := (toFormDisc D).record k (feA D c) (feB D d) D.rounds
    g ((toFormDisc D).outA k (feA D c) h) ((toFormDisc D).outB k (feB D d) h) h
  have hpt : ∀ k a b, (let h := D.record k a b D.rounds
      g (D.outA k a h) (D.outB k b h) h) = Ψ k (fprofA D a) (fprofB D b) := by
    intro k a b
    have hl : (D.record k a b D.rounds).length ≤ D.rounds := by rw [record_length]
    simp only [Ψ, record_toFormDisc D k a b D.rounds le_rfl]
    simp only [Equiv.symm_apply_apply, fact_fprofA D a k _ hl, fact_fprofB D b k _ hl]
  have h1 : ∀ k, (∫ a, ∫ b, (let h := D.record k a b D.rounds
      g (D.outA k a h) (D.outB k b h) h) ∂D.μB ∂D.μA) =
      ∫ a, ∫ b, Ψ k (fprofA D a) (fprofB D b) ∂D.μB ∂D.μA := by
    intro k
    refine integral_congr_ae (Filter.Eventually.of_forall fun a => ?_)
    refine integral_congr_ae (Filter.Eventually.of_forall fun b => ?_)
    exact hpt k a b
  have h2 : ∀ k c, ∫ b, Ψ k c (fprofB D b) ∂D.μB = ∑ d, (flawB D).real {d} * Ψ k c d :=
    fun k c => ReduceAux.integral_fin D.μB (fprofB_meas D) (Ψ k c)
  have h3 : ∀ k, (∫ a, ∫ b, Ψ k (fprofA D a) (fprofB D b) ∂D.μB ∂D.μA) =
      ∑ c, (flawA D).real {c} * ∑ d, (flawB D).real {d} * Ψ k c d := by
    intro k
    simp only [h2]
    exact ReduceAux.integral_fin D.μA (fprofA_meas D) (fun c => ∑ d, (flawB D).real {d} * Ψ k c d)
  unfold FormProtocol.mean FormDisc.mean
  simp only [h1, h3]
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Equiv.sum_comp (feA D).symm, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Equiv.sum_comp (feB D).symm, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Ψ, Equiv.apply_symm_apply]
  ring

/-- The law of a simulated record, cut by `trunc`, is a channel from Eve's symbols to a finite
set. -/
theorem Simulator.exists_channel {z N S : ℕ} (E : Simulator.{u} z N S) (R : ℕ) :
    ∃ W : (Fin N → Fin z) → Option (Fin R → Fin S) → ℝ, (∀ e c, 0 ≤ W e c) ∧
      (∀ e, ∑ c, W e c = 1) ∧
      ∀ {x y : ℕ} (P : Fin x → Fin y → Fin z → ℝ)
        (G : (Fin N → Fin x) → (Fin N → Fin y) → Option (Fin R → Fin S) → Bool),
        E.mean P (fun s t h => if G s t (trunc R S h) then 1 else 0) =
          ∑ s, ∑ t, ∑ e, (∏ r, P (s r) (t r) (e r)) *
            ∑ c, W e c * (if G s t c then 1 else 0) := by
  let _ : MeasurableSpace (Option (Fin R → Fin S)) := ⊤
  let _ : MeasurableSpace (List (Fin S)) := ⊤
  have hsim : ∀ e, Measurable (E.sim e) := fun e =>
    measurable_to_countable' fun h => E.sim_meas e h
  have hF : ∀ e, Measurable fun ω => trunc R S (E.sim e ω) := fun e =>
    (measurable_from_top : Measurable (trunc R S)).comp (hsim e)
  refine ⟨fun e c => (E.μE.map fun ω => trunc R S (E.sim e ω)).real {c},
    fun _ _ => measureReal_nonneg, fun e => ?_, ?_⟩
  · rw [sum_measureReal_singleton, Finset.coe_univ, probReal_univ]
  · intro x y P G
    have hint : ∀ e (φ : Option (Fin R → Fin S) → ℝ),
        Integrable (fun ω => φ (trunc R S (E.sim e ω))) E.μE := fun e φ =>
      (Integrable.of_finite : Integrable φ _).comp_measurable (hF e)
    unfold Simulator.mean
    beta_reduce
    have hi3 : ∀ s t e, Integrable (fun ω => (∏ r, P (s r) (t r) (e r)) *
        (if G s t (trunc R S (E.sim e ω)) then (1 : ℝ) else 0)) E.μE := fun s t e =>
      (hint e (fun c => if G s t c then 1 else 0)).const_mul _
    have hi2 : ∀ s t, Integrable (fun ω => ∑ e, (∏ r, P (s r) (t r) (e r)) *
        (if G s t (trunc R S (E.sim e ω)) then (1 : ℝ) else 0)) E.μE := fun s t =>
      integrable_finsetSum _ fun e _ => hi3 s t e
    have hi1 : ∀ s, Integrable (fun ω => ∑ t, ∑ e, (∏ r, P (s r) (t r) (e r)) *
        (if G s t (trunc R S (E.sim e ω)) then (1 : ℝ) else 0)) E.μE := fun s =>
      integrable_finsetSum _ fun t _ => hi2 s t
    rw [integral_finsetSum _ fun s _ => hi1 s]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [integral_finsetSum _ fun t _ => hi2 s t]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [integral_finsetSum _ fun e _ => hi3 s t e]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [integral_const_mul]
    congr 1
    exact ReduceAux.integral_fin E.μE (hF e) (fun c => if G s t c then 1 else 0)

end E18
