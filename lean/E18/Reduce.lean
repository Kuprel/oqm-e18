module

public import E18.Finite

/-!
# Private randomness reduces to finite coins

A `Protocol` may draw its private randomness from any probability space. In a protocol with `R`
rounds, everything a party does is fixed by its *profile*: for each of its inputs and each record
of length at most `R`, its next message and its key. There are finitely many profiles, so the law
of Alice's profile is a coin with finitely many faces, and likewise for Bob. The `Discussion` that
plays these coins (`toDisc`) has the same means as the protocol (`mean_toDisc`), so its error,
entropy, leakage and test gains are those of the protocol.
-/

open MeasureTheory Filter

universe u

@[expose] public noncomputable section
namespace E18
namespace ReduceAux

variable {x y n L : ℕ}

/-- A profile: for each input and each record of length at most `R`, the next message and the
key. -/
abbrev Prof (n x S L R : ℕ) : Type :=
  (Fin n → Fin x) → (k : Fin (R + 1)) → (Fin k → Fin S) → Fin S × Fin L

/-- What a profile does on a record (records longer than `R` do not occur). -/
def act {n x S L R : ℕ} (c : Prof n x S L R) (s : Fin n → Fin x) (h : List (Fin S)) :
    Fin S × Fin L :=
  if hk : h.length < R + 1 then c s ⟨h.length, hk⟩ h.get else c s ⟨0, R.succ_pos⟩ Fin.elim0

/-- Alice's profile when her randomness is `a`. -/
def profA (D : Protocol.{u} x y n L) (a : D.ΩA) : Prof n x D.size L D.rounds :=
  fun s _ v => (D.sayA s a (List.ofFn v), D.keyA s a (List.ofFn v))

/-- Bob's profile when his randomness is `b`. -/
def profB (D : Protocol.{u} x y n L) (b : D.ΩB) : Prof n y D.size L D.rounds :=
  fun t _ v => (D.sayB t b (List.ofFn v), D.keyB t b (List.ofFn v))

theorem profA_meas (D : Protocol.{u} x y n L) : Measurable (profA D) :=
  measurable_pi_iff.2 fun s => measurable_pi_iff.2 fun _ => measurable_pi_iff.2 fun v =>
    (D.sayA_meas s (List.ofFn v)).prodMk (D.keyA_meas s (List.ofFn v))

theorem profB_meas (D : Protocol.{u} x y n L) : Measurable (profB D) :=
  measurable_pi_iff.2 fun t => measurable_pi_iff.2 fun _ => measurable_pi_iff.2 fun v =>
    (D.sayB_meas t (List.ofFn v)).prodMk (D.keyB_meas t (List.ofFn v))

theorem act_profA (D : Protocol.{u} x y n L) (a : D.ΩA) (s : Fin n → Fin x)
    (h : List (Fin D.size)) (hh : h.length ≤ D.rounds) :
    act (profA D a) s h = (D.sayA s a h, D.keyA s a h) := by
  unfold act
  simp only [Nat.lt_succ_of_le hh, ↓reduceDIte]
  show (D.sayA s a (List.ofFn h.get), D.keyA s a (List.ofFn h.get)) = _
  rw [List.ofFn_get]

theorem act_profB (D : Protocol.{u} x y n L) (b : D.ΩB) (t : Fin n → Fin y)
    (h : List (Fin D.size)) (hh : h.length ≤ D.rounds) :
    act (profB D b) t h = (D.sayB t b h, D.keyB t b h) := by
  unfold act
  simp only [Nat.lt_succ_of_le hh, ↓reduceDIte]
  show (D.sayB t b (List.ofFn h.get), D.keyB t b (List.ofFn h.get)) = _
  rw [List.ofFn_get]

/-- The law of Alice's profile. -/
abbrev lawA (D : Protocol.{u} x y n L) : Measure (Prof n x D.size L D.rounds) :=
  D.μA.map (profA D)

/-- The law of Bob's profile. -/
abbrev lawB (D : Protocol.{u} x y n L) : Measure (Prof n y D.size L D.rounds) :=
  D.μB.map (profB D)

/-- Alice's profiles, numbered. -/
def eA (D : Protocol.{u} x y n L) :
    Prof n x D.size L D.rounds ≃ Fin (Fintype.card (Prof n x D.size L D.rounds)) :=
  Fintype.equivFin _

/-- Bob's profiles, numbered. -/
def eB (D : Protocol.{u} x y n L) :
    Prof n y D.size L D.rounds ≃ Fin (Fintype.card (Prof n y D.size L D.rounds)) :=
  Fintype.equivFin _

theorem sum_lawA (D : Protocol.{u} x y n L) : ∑ c, (lawA D).real {c} = 1 := by
  rw [sum_measureReal_singleton, Finset.coe_univ, probReal_univ]

theorem sum_lawB (D : Protocol.{u} x y n L) : ∑ c, (lawB D).real {c} = 1 := by
  rw [sum_measureReal_singleton, Finset.coe_univ, probReal_univ]

/-- The discussion that plays the laws of the two profiles as coins. -/
abbrev toDisc (D : Protocol.{u} x y n L) : Discussion x y n L where
  coinsA := Fintype.card (Prof n x D.size L D.rounds)
  coinsB := Fintype.card (Prof n y D.size L D.rounds)
  size := D.size
  rounds := D.rounds
  wA i := (lawA D).real {(eA D).symm i}
  wB j := (lawB D).real {(eB D).symm j}
  wA_nonneg _ := measureReal_nonneg
  wB_nonneg _ := measureReal_nonneg
  wA_sum := by rw [Equiv.sum_comp (eA D).symm fun c => (lawA D).real {c}, sum_lawA]
  wB_sum := by rw [Equiv.sum_comp (eB D).symm fun c => (lawB D).real {c}, sum_lawB]
  sayA s i h := (act ((eA D).symm i) s h).1
  sayB t j h := (act ((eB D).symm j) t h).1
  keyA s i h := (act ((eA D).symm i) s h).2
  keyB t j h := (act ((eB D).symm j) t h).2

theorem record_length (D : Protocol.{u} x y n L) (s : Fin n → Fin x) (t : Fin n → Fin y)
    (a : D.ΩA) (b : D.ΩB) (k : ℕ) : (D.record s t a b k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [Protocol.record, ih]

/-- The discussion, on the profiles of `a` and `b`, produces the record of the protocol. -/
theorem record_toDisc (D : Protocol.{u} x y n L) (s : Fin n → Fin x) (t : Fin n → Fin y)
    (a : D.ΩA) (b : D.ΩB) (k : ℕ) (hk : k ≤ D.rounds) :
    (toDisc D).record s t (eA D (profA D a)) (eB D (profB D b)) k = D.record s t a b k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hl : (D.record s t a b k).length ≤ D.rounds := by
      rw [record_length]
      omega
    simp only [Discussion.record, Protocol.record, ih (by omega)]
    simp only [Equiv.symm_apply_apply, act_profA D a s _ hl, act_profB D b t _ hl]

/-- The mean of a function of a finite-valued measurable map. -/
theorem integral_fin {Ω C : Type*} [MeasurableSpace Ω] [Fintype C] [MeasurableSpace C]
    [MeasurableSingletonClass C] (μ : Measure Ω) [IsFiniteMeasure μ] {F : Ω → C}
    (hF : Measurable F) (φ : C → ℝ) :
    ∫ ω, φ (F ω) ∂μ = ∑ c, (μ.map F).real {c} * φ c := by
  rw [← integral_map hF.aemeasurable (measurable_of_finite φ).aestronglyMeasurable,
    integral_fintype Integrable.of_finite]
  simp only [smul_eq_mul]

/-- Moving two sums out past three. -/
theorem sum_swap {A B C I J : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype I]
    [Fintype J] (F : A → B → C → I → J → ℝ) :
    ∑ a, ∑ b, ∑ c, ∑ i, ∑ j, F a b c i j = ∑ i, ∑ j, ∑ a, ∑ b, ∑ c, F a b c i j := by
  calc ∑ a, ∑ b, ∑ c, ∑ i, ∑ j, F a b c i j
      = ∑ a, ∑ b, ∑ i, ∑ c, ∑ j, F a b c i j :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_comm
    _ = ∑ a, ∑ i, ∑ b, ∑ c, ∑ j, F a b c i j :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ i, ∑ a, ∑ b, ∑ c, ∑ j, F a b c i j := Finset.sum_comm
    _ = ∑ i, ∑ a, ∑ b, ∑ j, ∑ c, F a b c i j :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ =>
          Finset.sum_congr rfl fun b _ => Finset.sum_comm
    _ = ∑ i, ∑ a, ∑ j, ∑ b, ∑ c, F a b c i j :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ i, ∑ j, ∑ a, ∑ b, ∑ c, F a b c i j :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm

end ReduceAux

open ReduceAux

/-- A protocol and the discussion that plays the laws of its profiles have the same means. -/
theorem mean_toDisc {x y z n L : ℕ} (D : Protocol.{u} x y n L) (P : Fin x → Fin y → Fin z → ℝ)
    (g : Fin L → Fin L → List (Fin D.size) → (Fin n → Fin z) → ℝ) :
    D.mean P g = (toDisc D).mean P g := by
  let Ψ : Prof n x D.size L D.rounds → Prof n y D.size L D.rounds → ℝ := fun c d =>
    ∑ s, ∑ t, ∑ e, (∏ r, P (s r) (t r) (e r)) *
      (let h := (toDisc D).record s t (eA D c) (eB D d) D.rounds
       g ((toDisc D).keyA s (eA D c) h) ((toDisc D).keyB t (eB D d) h) h e)
  have hpt : ∀ a b, (∑ s, ∑ t, ∑ e, (∏ r, P (s r) (t r) (e r)) *
      (let h := D.record s t a b D.rounds
       g (D.keyA s a h) (D.keyB t b h) h e)) = Ψ (profA D a) (profB D b) := by
    intro a b
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ =>
      Finset.sum_congr rfl fun e _ => ?_
    have hl : (D.record s t a b D.rounds).length ≤ D.rounds := by rw [record_length]
    simp only [record_toDisc D s t a b D.rounds le_rfl]
    simp only [Equiv.symm_apply_apply, act_profA D a s _ hl, act_profB D b t _ hl]
  have h1 : D.mean P g = ∫ a, ∫ b, Ψ (profA D a) (profB D b) ∂D.μB ∂D.μA := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun a => ?_)
    refine integral_congr_ae (Filter.Eventually.of_forall fun b => ?_)
    exact hpt a b
  have h2 : ∀ c, ∫ b, Ψ c (profB D b) ∂D.μB = ∑ d, (lawB D).real {d} * Ψ c d :=
    fun c => integral_fin D.μB (profB_meas D) (Ψ c)
  rw [h1]
  simp only [h2]
  rw [integral_fin D.μA (profA_meas D) (fun c => ∑ d, (lawB D).real {d} * Ψ c d)]
  unfold Discussion.mean
  rw [sum_swap]
  refine Eq.trans ?_ (Equiv.sum_comp (eA D) _)
  refine Finset.sum_congr rfl fun c _ => ?_
  refine Eq.trans (Finset.mul_sum _ _ _) (Eq.trans ?_ (Equiv.sum_comp (eB D) _))
  refine Finset.sum_congr rfl fun d _ => ?_
  simp only [Ψ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ =>
    Finset.sum_congr rfl fun e _ => ?_
  simp only [toDisc, Equiv.symm_apply_apply, lawA, lawB]
  ring

/-- The distance-based rate of the statement, for protocols, gives the same rate for discussions
with finite coins. -/
theorem secretRateFin_of {x y z : ℕ} {P : Fin x → Fin y → Fin z → ℝ} {r : ℝ}
    (h : secretRate.{u} P r) : secretRateFin P r := by
  intro ε hε
  filter_upwards [h ε hε] with n hn
  obtain ⟨L, D, hL, herr, hsec⟩ := hn
  refine ⟨L, toDisc D, hL, ?_, fun g => ?_⟩
  · have h' : D.err P = (toDisc D).mean P (fun k k' _ _ => if k = k' then 0 else 1) :=
      mean_toDisc D P _
    rw [← h']
    exact herr
  · have h' := hsec g
    rwa [mean_toDisc, mean_toDisc] at h'

theorem err_toDisc {x y z n L : ℕ} (D : Protocol.{u} x y n L) (P : Fin x → Fin y → Fin z → ℝ) :
    D.err P = (toDisc D).mean P (fun k k' _ _ => if k = k' then 0 else 1) :=
  mean_toDisc D P _

theorem keyEnt_toDisc {x y z n L : ℕ} (D : Protocol.{u} x y n L)
    (P : Fin x → Fin y → Fin z → ℝ) :
    D.keyEnt P = (toDisc D).mean P fun k _ _ _ =>
      -Real.log ((toDisc D).mean P fun k' _ _ _ => if k' = k then 1 else 0) := by
  unfold Protocol.keyEnt
  simp only [mean_toDisc]

theorem keyLeak_toDisc {x y z n L : ℕ} (D : Protocol.{u} x y n L)
    (P : Fin x → Fin y → Fin z → ℝ) :
    D.keyLeak P = (toDisc D).mean P fun k _ h e => Real.log
      (((toDisc D).mean P fun k' _ h' e' => if k' = k ∧ h' = h ∧ e' = e then 1 else 0) /
        (((toDisc D).mean P fun k' _ _ _ => if k' = k then 1 else 0) *
          ((toDisc D).mean P fun _ _ h' e' => if h' = h ∧ e' = e then 1 else 0))) := by
  unfold Protocol.keyLeak
  simp only [mean_toDisc]

end E18
