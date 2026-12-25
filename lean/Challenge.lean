module

public import Mathlib

/-!
# Challenge: bipartite bound information exists (Vienna problem 47, OQM E18)

Is there a distribution `P` of three finite random variables `X`, `Y`, `Z` (Alice's, Bob's and
Eve's symbols) from which no secret key can be extracted by two-way public discussion,
`S(X;Y‖Z) = 0`, although forming it costs secret key, `I_form(X;Y|Z) > 0`? Gisin and Wolf, and
Renner and Wolf (Definition 3), state the cost as positive intrinsic information `I(X;Y↓Z) > 0`,
which bounds `I_form` from below. `boundInformation` states that some distribution has all of these
properties, and `IsBoundInformation tableI` that the distribution of Table I of Pauwels, Gisin and
Renner does.

* `Protocol`: public discussion with private randomness from arbitrary probability spaces.
* `secretRate`, `strongSecretRate`, `weakSecretRate`: achievable key rates under distance-based,
  strong and weak secrecy; `S(X;Y‖Z) = 0` says that no positive rate is achievable.
* `intrinsicInfo`, `intrinsicInfoGen`: `I(X;Y↓Z)` in nats, over Eve's channels to finite alphabets
  and to arbitrary measurable spaces.
* `formationCost`: `I_form(X;Y|Z)` in bits (Renner and Wolf, Definition 5), with their coupling
  condition written as a bound on the advantage of every test, which the coupling implies.

`E18/Defs.lean`, which has the same definitions, explains each of them in its module
documentation. This file adds three theorems: `tableI_isBoundInformation` and
`boundInformation_holds`, which are Theorem 1 of Pauwels, Gisin and Renner (arXiv:2607.25838), and
`intrinsicInfo_le_formationCost`, the inequality `I(X; Y ↓ Z) ≤ I_form(X; Y | Z)` of Renner and
Wolf that the paper cites. Each `sorry` marks a statement to be proved; it is not a proof.
-/

open Filter MeasureTheory

universe u

@[expose] public noncomputable section
namespace E18

/-- A public discussion about `n` samples. Alice's private randomness is a sample `a` of the
probability space `(ΩA, μA)` and Bob's a sample `b` of `(ΩB, μB)`. The parties take turns, Alice
first, for `rounds` rounds; each message is a symbol of `Fin size` and is public, and at the end
each names a key in `Fin L`. Messages and keys depend on the party's symbols, its randomness and
the messages so far, newest first, and measurably on the randomness. -/
structure Protocol (x y n L : ℕ) : Type (u + 1) where
  ΩA : Type u
  ΩB : Type u
  [measA : MeasurableSpace ΩA]
  [measB : MeasurableSpace ΩB]
  μA : Measure ΩA
  μB : Measure ΩB
  [probA : IsProbabilityMeasure μA]
  [probB : IsProbabilityMeasure μB]
  (size rounds : ℕ)
  sayA : (Fin n → Fin x) → ΩA → List (Fin size) → Fin size
  sayB : (Fin n → Fin y) → ΩB → List (Fin size) → Fin size
  keyA : (Fin n → Fin x) → ΩA → List (Fin size) → Fin L
  keyB : (Fin n → Fin y) → ΩB → List (Fin size) → Fin L
  sayA_meas : ∀ s h, Measurable fun a => sayA s a h
  sayB_meas : ∀ t h, Measurable fun b => sayB t b h
  keyA_meas : ∀ s h, Measurable fun a => keyA s a h
  keyB_meas : ∀ t h, Measurable fun b => keyB t b h

attribute [instance] Protocol.measA Protocol.measB Protocol.probA Protocol.probB

/-- The public record after some rounds, newest message first. -/
def Protocol.record {x y n L : ℕ} (D : Protocol.{u} x y n L) (s : Fin n → Fin x)
    (t : Fin n → Fin y) (a : D.ΩA) (b : D.ΩB) : ℕ → List (Fin D.size)
  | 0 => []
  | k + 1 =>
    let h := D.record s t a b k
    (if Even k then D.sayA s a h else D.sayB t b h) :: h

/-- The mean of `g` over the source and the private randomness, where `g` sees both keys, the
public record and Eve's symbols. -/
def Protocol.mean {x y z n L : ℕ} (D : Protocol.{u} x y n L)
    (P : Fin x → Fin y → Fin z → ℝ)
    (g : Fin L → Fin L → List (Fin D.size) → (Fin n → Fin z) → ℝ) : ℝ :=
  ∫ a, ∫ b, ∑ s, ∑ t, ∑ e, (∏ r, P (s r) (t r) (e r)) *
    (let h := D.record s t a b D.rounds
     g (D.keyA s a h) (D.keyB t b h) h e) ∂D.μB ∂D.μA

/-- The probability that the keys differ. -/
def Protocol.err {x y z n L : ℕ} (D : Protocol.{u} x y n L) (P : Fin x → Fin y → Fin z → ℝ) :
    ℝ :=
  D.mean P fun k k' _ _ => if k = k' then 0 else 1

/-- The entropy `H(K_A) = E[−log p(K_A)]` of Alice's key, in nats. -/
def Protocol.keyEnt {x y z n L : ℕ} (D : Protocol.{u} x y n L) (P : Fin x → Fin y → Fin z → ℝ) :
    ℝ :=
  D.mean P fun k _ _ _ => -Real.log (D.mean P fun k' _ _ _ => if k' = k then 1 else 0)

/-- The information `I(K_A; Zⁿ, F) = E[log p(K_A, F, Zⁿ) / (p(K_A) p(F, Zⁿ))]` that the public
record `F` and Eve's symbols give about Alice's key, in nats. -/
def Protocol.keyLeak {x y z n L : ℕ} (D : Protocol.{u} x y n L)
    (P : Fin x → Fin y → Fin z → ℝ) : ℝ :=
  D.mean P fun k _ h e => Real.log
    ((D.mean P fun k' _ h' e' => if k' = k ∧ h' = h ∧ e' = e then 1 else 0) /
      ((D.mean P fun k' _ _ _ => if k' = k then 1 else 0) *
        (D.mean P fun _ _ h' e' => if h' = h ∧ e' = e then 1 else 0)))

/-- `r` secret bits per sample, distance-based: keys in a set of size `L` with `log₂ L ≥ n (r − ε)`
that agree, and that no test tells from a key uniform on the set and independent of the record
and of Eve's symbols. -/
def secretRate {x y z : ℕ} (P : Fin x → Fin y → Fin z → ℝ) (r : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∃ (L : ℕ) (D : Protocol.{u} x y n L),
    n * (r - ε) ≤ Real.logb 2 L ∧ D.err P ≤ ε ∧
    ∀ g : Fin L → List (Fin D.size) → (Fin n → Fin z) → Bool,
      |D.mean P (fun k _ h e => if g k h e then 1 else 0) -
        D.mean P (fun _ _ h e => (∑ k, if g k h e then 1 else 0) / (L : ℝ))| ≤ ε

/-- `r` secret bits per sample, strong mutual-information secrecy: keys in a set of size `L` with
`log₂ L ≥ n (r − ε)` that agree, are nearly uniform and nearly independent of the record and of
Eve's symbols. -/
def strongSecretRate {x y z : ℕ} (P : Fin x → Fin y → Fin z → ℝ) (r : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∃ (L : ℕ) (D : Protocol.{u} x y n L),
    n * (r - ε) ≤ Real.logb 2 L ∧ D.err P ≤ ε ∧ Real.log L - D.keyEnt P ≤ ε ∧ D.keyLeak P ≤ ε

/-- `r` secret bits per sample, weak mutual-information secrecy: as `strongSecretRate`, with the
uniformity and secrecy defects allowed to grow like `ε n`, and for each `ε` only some block length
`n`, as in the definition of Gohari, Günlü and Kramer. -/
def weakSecretRate {x y z : ℕ} (P : Fin x → Fin y → Fin z → ℝ) (r : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ n : ℕ, 0 < n ∧ ∃ (L : ℕ) (D : Protocol.{u} x y n L),
    n * (r - ε) ≤ Real.logb 2 L ∧ D.err P ≤ ε ∧ Real.log L - D.keyEnt P ≤ n * ε ∧
      D.keyLeak P ≤ n * ε

/-- The conditional mutual information `I(X;Y|W)`, in nats, of the joint weights `Q s t w`. -/
def condMutualInfo {x y k : ℕ} (Q : Fin x → Fin y → Fin k → ℝ) : ℝ :=
  ∑ s, ∑ t, ∑ w, Q s t w *
    Real.log (Q s t w * (∑ s', ∑ t', Q s' t' w) / ((∑ t', Q s t' w) * ∑ s', Q s' t w))

/-- A channel from `Fin z` to some finite alphabet `Fin k`. -/
def Channel (z : ℕ) : Type :=
  Σ k : ℕ, {C : Fin z → Fin k → ℝ // (∀ e w, 0 ≤ C e w) ∧ ∀ e, ∑ w, C e w = 1}

/-- The intrinsic information `I(X;Y↓Z)`: the infimum, over Eve's channels `Z → Z̄` to finite
alphabets, of `I(X;Y|Z̄)`. -/
def intrinsicInfo {x y z : ℕ} (P : Fin x → Fin y → Fin z → ℝ) : ℝ :=
  ⨅ C : Channel z, condMutualInfo fun s t w => ∑ e, P s t e * C.2.1 e w

/-- A channel from `Fin z` to an arbitrary measurable space `Ω`: the law `κ e` of its output on
input `e`. -/
structure GenChannel (z : ℕ) : Type (u + 1) where
  Ω : Type u
  [meas : MeasurableSpace Ω]
  κ : Fin z → Measure Ω
  [prob : ∀ e, IsProbabilityMeasure (κ e)]

attribute [instance] GenChannel.meas GenChannel.prob

/-- The joint law of `X = s`, `Y = t` and the channel output `Z̄`, as a measure on the output. -/
def GenChannel.slice {x y z : ℕ} (C : GenChannel.{u} z) (P : Fin x → Fin y → Fin z → ℝ)
    (s : Fin x) (t : Fin y) : Measure C.Ω :=
  ∑ e, (P s t e).toNNReal • C.κ e

/-- The law of the channel output `Z̄`. -/
def GenChannel.out {x y z : ℕ} (C : GenChannel.{u} z) (P : Fin x → Fin y → Fin z → ℝ) :
    Measure C.Ω :=
  ∑ s, ∑ t, C.slice P s t

/-- The conditional mutual information `I(X;Y|Z̄)`, in nats, for a channel to an arbitrary
measurable space: the mean, over the output `w`, of the mutual information of the conditional law
`p(s, t | w)`, the density of the slice of `(s, t)` with respect to the law of the output. -/
def condMutualInfoGen {x y z : ℕ} (P : Fin x → Fin y → Fin z → ℝ) (C : GenChannel.{u} z) : ℝ :=
  ∫ w, condMutualInfo (fun s t (_ : Fin 1) => ((C.slice P s t).rnDeriv (C.out P) w).toReal)
    ∂C.out P

/-- The intrinsic information `I(X;Y↓Z)` over channels to arbitrary measurable spaces. -/
def intrinsicInfoGen {x y z : ℕ} (P : Fin x → Fin y → Fin z → ℝ) : ℝ :=
  ⨅ C : GenChannel.{u} z, condMutualInfoGen P C

/-- Formation of `N` samples of `(X, Y)` from a shared secret key, the protocols of Renner and Wolf
(Definition 5). Alice and Bob both know a key `k`, uniform on `Fin K`. Alice's private randomness
is a sample `a` of the probability space `(ΩA, μA)` and Bob's a sample `b` of `(ΩB, μB)`,
independent of each other and of the key. The parties take turns, Alice first, for `rounds`
rounds; each message is a symbol of `Fin size` and is public. At the end Alice outputs `N` symbols
of `X` and Bob `N` symbols of `Y`. Messages and outputs depend on the key, the party's randomness
and the messages so far, newest first, and measurably on the randomness. -/
structure FormProtocol (x y N K : ℕ) : Type (u + 1) where
  ΩA : Type u
  ΩB : Type u
  [measA : MeasurableSpace ΩA]
  [measB : MeasurableSpace ΩB]
  μA : Measure ΩA
  μB : Measure ΩB
  [probA : IsProbabilityMeasure μA]
  [probB : IsProbabilityMeasure μB]
  (size rounds : ℕ)
  sayA : Fin K → ΩA → List (Fin size) → Fin size
  sayB : Fin K → ΩB → List (Fin size) → Fin size
  outA : Fin K → ΩA → List (Fin size) → Fin N → Fin x
  outB : Fin K → ΩB → List (Fin size) → Fin N → Fin y
  sayA_meas : ∀ k h, Measurable fun a => sayA k a h
  sayB_meas : ∀ k h, Measurable fun b => sayB k b h
  outA_meas : ∀ k h, Measurable fun a => outA k a h
  outB_meas : ∀ k h, Measurable fun b => outB k b h

attribute [instance] FormProtocol.measA FormProtocol.measB FormProtocol.probA FormProtocol.probB

/-- The public record of a formation protocol after some rounds, newest message first. -/
def FormProtocol.record {x y N K : ℕ} (D : FormProtocol.{u} x y N K) (k : Fin K) (a : D.ΩA)
    (b : D.ΩB) : ℕ → List (Fin D.size)
  | 0 => []
  | j + 1 =>
    let h := D.record k a b j
    (if Even j then D.sayA k a h else D.sayB k b h) :: h

/-- The mean of `g` over the key and the private randomness, where `g` sees Alice's and Bob's
outputs and the public record. -/
def FormProtocol.mean {x y N K : ℕ} (D : FormProtocol.{u} x y N K)
    (g : (Fin N → Fin x) → (Fin N → Fin y) → List (Fin D.size) → ℝ) : ℝ :=
  (∑ k, ∫ a, ∫ b, (let h := D.record k a b D.rounds
    g (D.outA k a h) (D.outB k b h) h) ∂D.μB ∂D.μA) / K

/-- Eve's simulation of a public record from her `N` symbols `e`: with private randomness `ω`, a
sample of the probability space `(ΩE, μE)`, she outputs the record `sim e ω`. -/
structure Simulator (z N size : ℕ) : Type (u + 1) where
  ΩE : Type u
  [measE : MeasurableSpace ΩE]
  μE : Measure ΩE
  [probE : IsProbabilityMeasure μE]
  sim : (Fin N → Fin z) → ΩE → List (Fin size)
  sim_meas : ∀ e h, MeasurableSet {ω | sim e ω = h}

attribute [instance] Simulator.measE Simulator.probE

/-- The mean of `g` over `N` samples of `(X, Y, Z)` and Eve's randomness, where `g` sees the
samples of `X` and `Y` and the record that Eve simulates from the samples of `Z`. -/
def Simulator.mean {x y z N size : ℕ} (E : Simulator.{u} z N size)
    (P : Fin x → Fin y → Fin z → ℝ)
    (g : (Fin N → Fin x) → (Fin N → Fin y) → List (Fin size) → ℝ) : ℝ :=
  ∫ ω, ∑ s, ∑ t, ∑ e, (∏ r, P (s r) (t r) (e r)) * g s t (E.sim e ω) ∂E.μE

/-- `P` can be formed from `r` secret bits per sample (Renner and Wolf, Definition 5): for every
`ε > 0` and all large `N`, from a shared key of `⌊r N⌋` bits some protocol produces outputs that,
together with the public record, no test tells from `N` samples of `(X, Y)` together with a record
that Eve simulates from her `N` samples of `Z`, with advantage more than `ε`. -/
def formable {x y z : ℕ} (P : Fin x → Fin y → Fin z → ℝ) (r : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∃ (D : FormProtocol.{u} x y N (2 ^ ⌊r * N⌋₊))
    (E : Simulator.{u} z N D.size),
    ∀ g : (Fin N → Fin x) → (Fin N → Fin y) → List (Fin D.size) → Bool,
      |D.mean (fun s t h => if g s t h then 1 else 0) -
        E.mean P (fun s t h => if g s t h then 1 else 0)| ≤ ε

/-- The information of formation `I_form(X;Y|Z)` (Renner and Wolf, Definition 5), in bits per
sample: the infimum of the rates `r ≥ 0` at which `P` can be formed. -/
def formationCost {x y z : ℕ} (P : Fin x → Fin y → Fin z → ℝ) : ℝ :=
  sInf {r : ℝ | 0 ≤ r ∧ formable.{u} P r}

/-- `P` is a distribution with bound information: no positive secret-key rate, under each of the
three definitions, but positive intrinsic information, under both definitions, and positive
information of formation. -/
def IsBoundInformation {x y z : ℕ} (P : Fin x → Fin y → Fin z → ℝ) : Prop :=
  (∀ s t e, 0 ≤ P s t e) ∧ ∑ s, ∑ t, ∑ e, P s t e = 1 ∧
    (∀ r : ℝ, 0 < r → ¬ secretRate.{u} P r) ∧
    (∀ r : ℝ, 0 < r → ¬ strongSecretRate.{u} P r) ∧
    (∀ r : ℝ, 0 < r → ¬ weakSecretRate.{u} P r) ∧
    0 < intrinsicInfo P ∧ 0 < intrinsicInfoGen.{u} P ∧ 0 < formationCost.{u} P

/-- The distribution of Table I of Pauwels, Gisin and Renner, in units of 1/36: Alice's bit `s`,
Bob's bit `t` and Eve's symbol `e`, with `e = 2` the erasure `⊥`. -/
def tableI (s t : Fin 2) (e : Fin 3) : ℝ :=
  (![![![5, 0, 5], ![2, 2, 4]], ![![2, 2, 4], ![0, 5, 5]]] : Fin 2 → Fin 2 → Fin 3 → ℝ) s t e / 36

-- Vienna 47
/-- Bound information exists: some distribution has bound information. Claimed by Pauwels, Gisin
and Renner (arXiv:2607.25838, Theorem 1), for the distribution `tableI`. -/
def boundInformation : Prop :=
  ∃ (x y z : ℕ) (P : Fin x → Fin y → Fin z → ℝ), IsBoundInformation.{u} P

/-- **Theorem 1 of Pauwels, Gisin and Renner.** The distribution of their Table I has no positive
secret-key rate under distance-based, strong and weak secrecy, but positive intrinsic information,
over channels to finite alphabets and to arbitrary measurable spaces, and positive information of
formation. -/
theorem tableI_isBoundInformation : IsBoundInformation.{u} tableI := by
  sorry

/-- **Vienna problem 47.** Bound information exists. -/
theorem boundInformation_holds : boundInformation.{u} := by
  sorry

/-- `I(X;Y↓Z) ≤ log 2 · I_form(X;Y|Z)`: the intrinsic information (in nats) is a lower bound on
the information of formation (in bits), the theorem of Renner and Wolf. -/
theorem intrinsicInfo_le_formationCost {x y z : ℕ} (P : Fin x → Fin y → Fin z → ℝ)
    (hP0 : ∀ s t e, 0 ≤ P s t e) (hP1 : ∑ s, ∑ t, ∑ e, P s t e = 1) :
    intrinsicInfo P ≤ Real.log 2 * formationCost.{u} P := by
  sorry

end E18
