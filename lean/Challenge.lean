module

public import Mathlib

/-!
# Challenge: bipartite bound information exists (Vienna problem 47, OQM E18)

There is a joint distribution `P` of three finite random variables `X, Y, Z` (Alice's, Bob's and
Eve's symbols) such that no public discussion between Alice and Bob distils a secret key from `P` at
any positive rate (`secretRate`), and Eve cannot process `Z` so that `X` and `Y` become
conditionally independent (`explainedByEve`), which means that making `P` costs secret key.

The definitions are copied without change from `lean/math/ViennaTargets.lean` of the submitter's
quantum library (`blockDim` from the shared definitions, the rest from section 29), as is
`E18/Defs.lean`; this file adds the theorem `boundInformation_holds`. The `sorry` marks the
statement to be proved; it is not a proof.
-/

open Filter

@[expose] public noncomputable section
namespace E18

/-- The dimension of `⌊r n⌋` qubits. -/
def blockDim (r : ℝ) (n : ℕ) : ℕ := 2 ^ ⌊r * n⌋₊

/-- A public discussion about `n` symbols each, with private coins. The parties take turns, every
message is public, and at the end each names a key of size `L`. -/
structure Discussion (x y n L : ℕ) where
  (coinsA coinsB size rounds : ℕ)
  coins_pos : 0 < coinsA ∧ 0 < coinsB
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
  ∑ s, ∑ t, ∑ e, ∑ i, ∑ j, (∏ r, P (s r) (t r) (e r)) / (D.coinsA * D.coinsB) *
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

/-- Eve can process her symbol so that `X` and `Y` become independent given the result. -/
def explainedByEve {x y z : ℕ} (P : Fin x → Fin y → Fin z → ℝ) : Prop :=
  ∃ (k : ℕ) (C : Fin z → Fin k → ℝ), (∀ e w, 0 ≤ C e w) ∧ (∀ e, ∑ w, C e w = 1) ∧
    let Q := fun s t w => ∑ e, P s t e * C e w
    ∀ s t w, Q s t w * ∑ s', ∑ t', Q s' t' w = (∑ t', Q s t' w) * ∑ s', Q s' t w

-- Vienna 47
/-- A distribution that costs secret bits to make but yields none. The cost is zero exactly when
`explainedByEve` holds, because the intrinsic information bounds it from below and is attained
for finite alphabets. Claimed. -/
def boundInformation : Prop :=
  ∃ (x y z : ℕ) (P : Fin x → Fin y → Fin z → ℝ), (∀ s t e, 0 ≤ P s t e) ∧
    ∑ s, ∑ t, ∑ e, P s t e = 1 ∧ (∀ r : ℝ, 0 < r → ¬ secretRate P r) ∧ ¬ explainedByEve P

/-- **Vienna problem 47.** Bound information exists: some distribution costs secret bits to make
(Eve cannot explain it) but yields none. -/
theorem boundInformation_holds : boundInformation := by
  sorry

end E18
