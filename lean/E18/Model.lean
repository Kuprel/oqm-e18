module

public import E18.Defs
public import E18.Tensor

/-!
# The probability space of one discussion

For a discussion `D` of `n` symbols, the space `Space D` holds Alice's bits, Bob's bits, the latent
bits and both coins (`Src D`, with weights `w₀ D`: the source `Qv` on each coordinate and uniform
coins), followed by Eve's symbols `Zⁿ` and the auxiliary symbols `Jⁿ` (`prodNoise`). Summing out
the latent bits and `Jⁿ` gives back the weights of `Discussion.mean` for `Pv` (see `Bridge`).
-/

open Finset

@[expose] public noncomputable section
namespace E18

variable {n L : ℕ}

/-- Alice's bits, Bob's bits, the latent bits, Alice's coin and Bob's coin. -/
abbrev Src (D : Discussion 2 2 n L) : Type :=
  (Fin n → Fin 2) × (Fin n → Fin 2) × (Fin n → Fin 2) × Fin D.coinsA × Fin D.coinsB

namespace ModelAux

/-- The source, with its latent bit, sums to one over all three strings. -/
theorem sumQ : ∑ s : Fin n → Fin 2, ∑ t : Fin n → Fin 2, ∑ l : Fin n → Fin 2,
    ∏ r, Qv (s r) (t r) (l r) = 1 := by
  calc ∑ s : Fin n → Fin 2, ∑ t : Fin n → Fin 2, ∑ l : Fin n → Fin 2, ∏ r, Qv (s r) (t r) (l r)
      = ∑ s : Fin n → Fin 2, ∑ t : Fin n → Fin 2, ∏ r, ∑ c, Qv (s r) (t r) c := by
        refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
        exact (Fintype.prod_sum fun r c => Qv (s r) (t r) c).symm
    _ = ∑ s : Fin n → Fin 2, ∏ r, ∑ b, ∑ c, Qv (s r) b c := by
        refine Finset.sum_congr rfl fun s _ => ?_
        exact (Fintype.prod_sum fun r b => ∑ c, Qv (s r) b c).symm
    _ = ∏ _r : Fin n, ∑ a, ∑ b, ∑ c, Qv a b c :=
        (Fintype.prod_sum fun (_ : Fin n) a => ∑ b, ∑ c, Qv a b c).symm
    _ = 1 := by rw [Qv_sum, Finset.prod_const_one]

end ModelAux

/-- The source with its latent bits on each coordinate, and uniform coins. -/
def w₀ (D : Discussion 2 2 n L) : FinProb (Src D) where
  w ω := (∏ r, Qv (ω.1 r) (ω.2.1 r) (ω.2.2.1 r)) / (D.coinsA * D.coinsB)
  nonneg := by
    intro ω
    exact div_nonneg (Finset.prod_nonneg fun _ _ => Qv_nonneg _ _ _)
      (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  sum_one := by
    have hc : ((D.coinsA : ℝ) * D.coinsB) ≠ 0 :=
      mul_ne_zero (Nat.cast_ne_zero.2 D.coins_pos.1.ne') (Nat.cast_ne_zero.2 D.coins_pos.2.ne')
    have hij : ∀ x : ℝ,
        ∑ _i : Fin D.coinsA, ∑ _j : Fin D.coinsB, x / (D.coinsA * D.coinsB) = x := by
      intro x
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [← mul_assoc]
      exact mul_div_cancel₀ x hc
    simp only [Fintype.sum_prod_type, hij]
    exact ModelAux.sumQ

/-- The latent bit of coordinate `r`. -/
def lat (D : Discussion 2 2 n L) (r : Fin n) (ω : Src D) : Fin 2 := ω.2.2.1 r

/-- The whole space: the source, then Eve's symbols `Zⁿ` and the auxiliary symbols `Jⁿ`. -/
abbrev Space (D : Discussion 2 2 n L) : Type := Src D × ((Fin n → Fin 3) × (Fin n → Fin 2))

/-- The weights of the whole space. -/
def μ (D : Discussion 2 2 n L) : FinProb (Space D) := prodNoise (w₀ D) (lat D)

/-- The public record. -/
def rec0 (D : Discussion 2 2 n L) (ω : Src D) : List (Fin D.size) :=
  D.record ω.1 ω.2.1 ω.2.2.2.1 ω.2.2.2.2 D.rounds

/-- Alice's key. -/
def keyA0 (D : Discussion 2 2 n L) (ω : Src D) : Fin L := D.keyA ω.1 ω.2.2.2.1 (rec0 D ω)

/-- Bob's key. -/
def keyB0 (D : Discussion 2 2 n L) (ω : Src D) : Fin L := D.keyB ω.2.1 ω.2.2.2.2 (rec0 D ω)

/-- The record, as a variable of the whole space. -/
def Hr (D : Discussion 2 2 n L) (ω : Space D) : List (Fin D.size) := rec0 D ω.1

/-- Alice's key, as a variable of the whole space. -/
def K (D : Discussion 2 2 n L) (ω : Space D) : Fin L := keyA0 D ω.1

/-- Bob's key, as a variable of the whole space. -/
def Kb (D : Discussion 2 2 n L) (ω : Space D) : Fin L := keyB0 D ω.1

/-- Eve's symbols. -/
def Zv (D : Discussion 2 2 n L) (ω : Space D) : Fin n → Fin 3 := ω.2.1

/-- The auxiliary symbols: the latent bits through the symmetric channel. -/
def Jv (D : Discussion 2 2 n L) (ω : Space D) : Fin n → Fin 2 := ω.2.2

end E18
