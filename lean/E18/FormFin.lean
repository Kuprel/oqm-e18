module

public import E18.Defs
public import E18.Info

/-!
# Formation with finite coins, and the ideal law

The proof of `intrinsicInfo P ≤ log 2 · formationCost P` works on finite probability spaces.

* `FormDisc` is a formation protocol whose private randomness is a coin with finitely many faces
  and arbitrary weights. `FormDisc.prob` is the finite probability space of the key and the two
  coins; `xA`, `yB` and `hist` are Alice's output, Bob's output and the public record on it.
* `trunc R S h` is the record `h` as a vector of length `R`, if it has that length.
* `idealProb P W` is the law of `N` samples of `(X, Y, Z)` together with the output of a channel
  `W` from the samples of `Z` to a finite set.
-/

open Finset

@[expose] public noncomputable section
namespace E18

/-- A formation protocol with private coins of arbitrary weights `wA` and `wB`. -/
structure FormDisc (x y N K : ℕ) where
  (coinsA coinsB size rounds : ℕ)
  wA : Fin coinsA → ℝ
  wB : Fin coinsB → ℝ
  wA_nonneg : ∀ i, 0 ≤ wA i
  wB_nonneg : ∀ j, 0 ≤ wB j
  wA_sum : ∑ i, wA i = 1
  wB_sum : ∑ j, wB j = 1
  sayA : Fin K → Fin coinsA → List (Fin size) → Fin size
  sayB : Fin K → Fin coinsB → List (Fin size) → Fin size
  outA : Fin K → Fin coinsA → List (Fin size) → Fin N → Fin x
  outB : Fin K → Fin coinsB → List (Fin size) → Fin N → Fin y

variable {x y N K : ℕ}

/-- The public record after some rounds, newest message first. -/
def FormDisc.record (D : FormDisc x y N K) (k : Fin K) (i : Fin D.coinsA) (j : Fin D.coinsB) :
    ℕ → List (Fin D.size)
  | 0 => []
  | m + 1 =>
    let h := D.record k i j m
    (if Even m then D.sayA k i h else D.sayB k j h) :: h

/-- The mean of `g` over the key and the coins. -/
def FormDisc.mean (D : FormDisc x y N K)
    (g : (Fin N → Fin x) → (Fin N → Fin y) → List (Fin D.size) → ℝ) : ℝ :=
  ∑ k, ∑ i, ∑ j, D.wA i * D.wB j / K *
    (let h := D.record k i j D.rounds
     g (D.outA k i h) (D.outB k j h) h)

/-- The final public record, on the key and the two coins. -/
def FormDisc.hist (D : FormDisc x y N K) (ω : Fin K × Fin D.coinsA × Fin D.coinsB) :
    List (Fin D.size) :=
  D.record ω.1 ω.2.1 ω.2.2 D.rounds

/-- Alice's output, on the key and the two coins. -/
def FormDisc.xA (D : FormDisc x y N K) (ω : Fin K × Fin D.coinsA × Fin D.coinsB) : Fin N → Fin x :=
  D.outA ω.1 ω.2.1 (D.hist ω)

/-- Bob's output, on the key and the two coins. -/
def FormDisc.yB (D : FormDisc x y N K) (ω : Fin K × Fin D.coinsA × Fin D.coinsB) : Fin N → Fin y :=
  D.outB ω.1 ω.2.2 (D.hist ω)

/-- The finite probability space of the key, uniform on `Fin K`, and the two coins. -/
def FormDisc.prob (D : FormDisc x y N K) (hK : 0 < K) :
    FinProb (Fin K × Fin D.coinsA × Fin D.coinsB) where
  w ω := D.wA ω.2.1 * D.wB ω.2.2 / K
  nonneg ω := div_nonneg (mul_nonneg (D.wA_nonneg _) (D.wB_nonneg _)) (Nat.cast_nonneg K)
  sum_one := by
    have hK' : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hK.ne'
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type, ← Finset.sum_div, ← Finset.mul_sum, D.wB_sum, mul_one,
      D.wA_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp

/-- The mean of a formation discussion is a mean over `FormDisc.prob`. -/
theorem FormDisc.mean_eq (D : FormDisc x y N K) (hK : 0 < K)
    (g : (Fin N → Fin x) → (Fin N → Fin y) → List (Fin D.size) → ℝ) :
    D.mean g = ∑ ω, (D.prob hK).w ω * g (D.xA ω) (D.yB ω) (D.hist ω) := by
  simp only [FormDisc.mean, Fintype.sum_prod_type]
  rfl

/-- The record `h` as a vector of length `R`, if it has that length. -/
def trunc (R S : ℕ) (h : List (Fin S)) : Option (Fin R → Fin S) :=
  if hl : h.length = R then some fun i => h.get (Fin.cast hl.symm i) else none

/-- The law of `N` samples `(s, t, e)` of `(X, Y, Z)` and of the output `c` of a channel `W` from
the samples `e` of `Z` to a finite set `β`. -/
def idealProb {x y z : ℕ} (P : Fin x → Fin y → Fin z → ℝ) (hP0 : ∀ s t e, 0 ≤ P s t e)
    (hP1 : ∑ s, ∑ t, ∑ e, P s t e = 1) (N : ℕ) {β : Type*} [Fintype β]
    (W : (Fin N → Fin z) → β → ℝ) (hW0 : ∀ e c, 0 ≤ W e c) (hW1 : ∀ e, ∑ c, W e c = 1) :
    FinProb ((Fin N → Fin x) × (Fin N → Fin y) × (Fin N → Fin z) × β) where
  w v := (∏ r, P (v.1 r) (v.2.1 r) (v.2.2.1 r)) * W v.2.2.1 v.2.2.2
  nonneg v := mul_nonneg (Finset.prod_nonneg fun r _ => hP0 _ _ _) (hW0 _ _)
  sum_one := by
    have hprod : ∑ s : Fin N → Fin x, ∑ t : Fin N → Fin y, ∑ e : Fin N → Fin z,
        ∏ r, P (s r) (t r) (e r) = 1 := by
      let eqv : (Fin N → Fin x × Fin y × Fin z) ≃
          (Fin N → Fin x) × (Fin N → Fin y) × (Fin N → Fin z) :=
        { toFun := fun u => (fun r => (u r).1, fun r => (u r).2.1, fun r => (u r).2.2)
          invFun := fun p r => (p.1 r, p.2.1 r, p.2.2 r)
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      calc ∑ s : Fin N → Fin x, ∑ t : Fin N → Fin y, ∑ e : Fin N → Fin z,
            ∏ r, P (s r) (t r) (e r)
          = ∑ p : (Fin N → Fin x) × (Fin N → Fin y) × (Fin N → Fin z),
              ∏ r, P (p.1 r) (p.2.1 r) (p.2.2 r) := by
            simp only [Fintype.sum_prod_type]
        _ = ∑ u : Fin N → Fin x × Fin y × Fin z, ∏ r, P (u r).1 (u r).2.1 (u r).2.2 :=
            (Fintype.sum_equiv eqv _ _ (fun _ => rfl)).symm
        _ = ∏ _r : Fin N, ∑ a : Fin x × Fin y × Fin z, P a.1 a.2.1 a.2.2 :=
            (Fintype.prod_sum fun (_ : Fin N) (a : Fin x × Fin y × Fin z) =>
              P a.1 a.2.1 a.2.2).symm
        _ = 1 := by
            refine Finset.prod_eq_one fun _ _ => ?_
            simp only [Fintype.sum_prod_type]
            exact hP1
    simp only [Fintype.sum_prod_type, ← Finset.mul_sum, hW1, mul_one]
    exact hprod

end E18
