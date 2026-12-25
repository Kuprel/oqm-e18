module

public import E18.Defs

/-!
# Discussions with finite private coins

The proof works with `Discussion`, a protocol whose private randomness is a coin with finitely
many faces and arbitrary weights. `Reduce` shows that every `Protocol` has the same means as some
`Discussion`, so the statement's definitions, which use `Protocol`, reduce to these.
-/

open Filter

@[expose] public noncomputable section
namespace E18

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

/-- `secretRate` for discussions with finite coins. -/
def secretRateFin {x y z : ℕ} (P : Fin x → Fin y → Fin z → ℝ) (r : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∃ (L : ℕ) (D : Discussion x y n L),
    n * (r - ε) ≤ Real.logb 2 L ∧
    D.mean P (fun k k' _ _ => if k = k' then 0 else 1) ≤ ε ∧
    ∀ g : Fin L → List (Fin D.size) → (Fin n → Fin z) → Bool,
      |D.mean P (fun k _ h e => if g k h e then 1 else 0) -
        D.mean P (fun _ _ h e => (∑ k, if g k h e then 1 else 0) / (L : ℝ))| ≤ ε

end E18
