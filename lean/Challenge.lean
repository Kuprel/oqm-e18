module

public import Mathlib

/-!
# Challenge: bipartite bound information exists (Vienna problem 47, OQM E18)

Is there a distribution `P` of three finite random variables `X`, `Y`, `Z` (Alice's, Bob's and
Eve's symbols) with zero secret-key rate `S(X;Y‖Z) = 0` under two-way public discussion but
positive intrinsic information `I(X;Y↓Z) > 0`? `boundInformation` states that there is.

* **Discussions.** The parties take turns for a fixed number of rounds, every message comes from
  one finite alphabet and is public, and each party has a private coin with arbitrary weights.
  This covers every protocol with finitely many rounds and finite message alphabets: a party's
  randomized strategy is a probability distribution over its finitely many deterministic
  strategies, so its coin can be taken to be the choice of a deterministic strategy.
* **Secret-key rate.** `secretRate P r` says that for every `ε > 0` and all large `n` a discussion
  about `n` symbols gives keys of `⌊r n⌋` bits that disagree with probability at most `ε`, and that
  no test tells Alice's key, with the record and Eve's symbols, from a uniform key independent of
  them with advantage more than `ε`. This distance-based criterion is implied by strong secrecy
  (by Pinsker's inequality), so excluding every positive rate under it excludes it under strong
  secrecy as well; Maurer and Wolf showed that weak secrecy gives the same rates as strong secrecy.
* **Intrinsic information.** `intrinsicInfo P` is the infimum, over Eve's channels from `Z` to
  any finite alphabet, of the conditional mutual information `I(X;Y|Z̄)` in nats (Maurer and Wolf).
  Christandl, Renner and Wolf showed that outputs of size `|Z|` already reach the infimum, so
  finite alphabets lose nothing.

`blockDim`, `Discussion.record` and the error and secrecy tests of `secretRate` are those of
`lean/math/ViennaTargets.lean` (section 29) of the quantum library. The coin weights of
`Discussion` and the definitions `condMutualInfo` and `intrinsicInfo` were added on 24 December
2026, after a first proof of the narrower target there (uniform coins, and the condition that no
channel makes `X` and `Y` conditionally independent in place of positive intrinsic information).
This is Theorem 1 of Pauwels, Gisin and Renner (arXiv:2607.25838). The definitions are those of
`E18/Defs.lean`; this file adds the theorem `boundInformation_holds`. The `sorry` marks the
statement to be proved; it is not a proof.
-/

open Filter

@[expose] public noncomputable section
namespace E18

/-- The dimension of `⌊r n⌋` qubits. -/
def blockDim (r : ℝ) (n : ℕ) : ℕ := 2 ^ ⌊r * n⌋₊

/-- A public discussion about `n` symbols each, with private coins of arbitrary weights `wA` and
`wB`. The parties take turns, every message is public, and at the end each names a key of size
`L`. -/
structure Discussion (x y n L : ℕ) where
  (coinsA coinsB size rounds : ℕ)
  wA : Fin coinsA → ℝ
  wB : Fin coinsB → ℝ
  wA_nonneg : ∀ i, 0 ≤ wA i
  wB_nonneg : ∀ j, 0 ≤ wB j
  wA_sum : ∑ i, wA i = 1
  wB_sum : ∑ j, wB j = 1
  sayA : (Fin n → Fin x) → Fin coinsA → List (Fin size) → Fin size
  sayB : (Fin n → Fin y) → Fin coinsB → List (Fin size) → Fin size
  keyA : (Fin n → Fin x) → Fin coinsA → List (Fin size) → Fin L
  keyB : (Fin n → Fin y) → Fin coinsB → List (Fin size) → Fin L

/-- The public record after some rounds, newest message first. -/
def Discussion.record {x y n L : ℕ} (D : Discussion x y n L) (s : Fin n → Fin x)
    (t : Fin n → Fin y) (i : Fin D.coinsA) (j : Fin D.coinsB) : ℕ → List (Fin D.size)
  | 0 => []
  | k + 1 =>
    let h := D.record s t i j k
    (if Even k then D.sayA s i h else D.sayB t j h) :: h

/-- The mean of `g` over the source and the coins, where `g` sees both keys, the public record and
Eve's symbols. -/
def Discussion.mean {x y z n L : ℕ} (D : Discussion x y n L)
    (P : Fin x → Fin y → Fin z → ℝ)
    (g : Fin L → Fin L → List (Fin D.size) → (Fin n → Fin z) → ℝ) : ℝ :=
  ∑ s, ∑ t, ∑ e, ∑ i, ∑ j, (∏ r, P (s r) (t r) (e r)) * (D.wA i * D.wB j) *
    let h := D.record s t i j D.rounds
    g (D.keyA s i h) (D.keyB t j h) h e

/-- `r` secret bits per symbol: the keys agree, and no test tells Alice's key from a uniform one
that is independent of the record and of Eve's symbols. -/
def secretRate {x y z : ℕ} (P : Fin x → Fin y → Fin z → ℝ) (r : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∃ D : Discussion x y n (blockDim r n),
    D.mean P (fun k k' _ _ => if k = k' then 0 else 1) ≤ ε ∧
    ∀ g : Fin (blockDim r n) → List (Fin D.size) → (Fin n → Fin z) → Bool,
      |D.mean P (fun k _ h e => if g k h e then 1 else 0) -
        D.mean P (fun _ _ h e => (∑ k, if g k h e then 1 else 0) / (blockDim r n : ℝ))| ≤ ε

/-- The conditional mutual information `I(X;Y|W)`, in nats, of the joint weights `Q s t w`. -/
def condMutualInfo {x y k : ℕ} (Q : Fin x → Fin y → Fin k → ℝ) : ℝ :=
  ∑ s, ∑ t, ∑ w, Q s t w *
    Real.log (Q s t w * (∑ s', ∑ t', Q s' t' w) / ((∑ t', Q s t' w) * ∑ s', Q s' t w))

/-- A channel from `Fin z` to some finite alphabet `Fin k`. -/
def Channel (z : ℕ) : Type :=
  Σ k : ℕ, {C : Fin z → Fin k → ℝ // (∀ e w, 0 ≤ C e w) ∧ ∀ e, ∑ w, C e w = 1}

/-- The intrinsic information `I(X;Y↓Z)`: the infimum, over Eve's channels `Z → Z̄`, of
`I(X;Y|Z̄)`. -/
def intrinsicInfo {x y z : ℕ} (P : Fin x → Fin y → Fin z → ℝ) : ℝ :=
  ⨅ C : Channel z, condMutualInfo fun s t w => ∑ e, P s t e * C.2.1 e w

-- Vienna 47
/-- Bound information exists: a distribution with no positive secret-key rate but positive
intrinsic information. Claimed by Pauwels, Gisin and Renner (arXiv:2607.25838, Theorem 1). -/
def boundInformation : Prop :=
  ∃ (x y z : ℕ) (P : Fin x → Fin y → Fin z → ℝ), (∀ s t e, 0 ≤ P s t e) ∧
    ∑ s, ∑ t, ∑ e, P s t e = 1 ∧ (∀ r : ℝ, 0 < r → ¬ secretRate P r) ∧ 0 < intrinsicInfo P

/-- **Vienna problem 47.** Bound information exists: some distribution has positive intrinsic
information but no positive secret-key rate. -/
theorem boundInformation_holds : boundInformation := by
  sorry

end E18
