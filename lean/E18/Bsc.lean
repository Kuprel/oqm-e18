module

public import Mathlib

/-!
# The binary symmetric channel with crossover 1/5 contracts information by 9/25

With `c = 3/5` and `δ = 1/5`, `g x = h (δ + c x) − c² h x` is convex on `[0, 1]`, where `h` is the
binary entropy `Real.binEntropy`: `g'' x = c² (h'' (δ + c x) − h'' x) ≥ 0` because
`h'' y = −1/(y (1 − y))` and `δ + c x` is nearer to 1/2 than `x`. Jensen's inequality for `g` is
`sdpi`, the strong data-processing inequality of the channel on a binary input: a bit with
`P(1) = x_i` with probability `p_i`, sent through the channel, keeps at most 9/25 of its
information.
-/

open Real Finset

@[expose] public noncomputable section
namespace E18

namespace BscAux

/-- `1/a + 1/(1 - a) = 1/(a (1 - a))` for `0 < a < 1`. -/
theorem one_div_add_one_div_one_sub {a : ℝ} (ha : 0 < a) (hb : 0 < 1 - a) :
    1 / a + 1 / (1 - a) = 1 / (a * (1 - a)) := by
  rw [div_add_div _ _ ha.ne' hb.ne', show 1 * (1 - a) + a * 1 = (1 : ℝ) by ring]

/-- The affine map `x ↦ 1/5 + 3/5 x` has derivative `3/5`. -/
theorem hasDerivAt_lin (x : ℝ) : HasDerivAt (fun y : ℝ => 1/5 + 3/5 * y) (3/5 * 1) x :=
  ((hasDerivAt_id' (x := x)).const_mul (3/5 : ℝ)).const_add (1/5 : ℝ)

/-- The first derivative of `g` on `(0, 1)`. -/
theorem hasDerivAt_g {x : ℝ} (h0 : 0 < x) (h1 : x < 1) :
    HasDerivAt (fun x : ℝ => binEntropy (1/5 + 3/5 * x) - 9/25 * binEntropy x)
      (3/5 * (log (1 - (1/5 + 3/5 * x)) - log (1/5 + 3/5 * x)) -
        9/25 * (log (1 - x) - log x)) x := by
  have hy0 : (0 : ℝ) < 1/5 + 3/5 * x := by linarith
  have hy1 : (1/5 + 3/5 * x : ℝ) < 1 := by linarith
  have hA := (hasDerivAt_binEntropy hy0.ne' hy1.ne).comp x (hasDerivAt_lin x)
  have hB := (hasDerivAt_binEntropy h0.ne' h1.ne).const_mul (9/25 : ℝ)
  exact (hA.fun_sub hB).congr_deriv (by ring)

/-- The second derivative of `g` on `(0, 1)`. -/
theorem hasDerivAt_g1 {x : ℝ} (h0 : 0 < x) (h1 : x < 1) :
    HasDerivAt (fun x : ℝ => 3/5 * (log (1 - (1/5 + 3/5 * x)) - log (1/5 + 3/5 * x)) -
        9/25 * (log (1 - x) - log x))
      (3/5 * (-(3/5) / (1 - (1/5 + 3/5 * x)) - 3/5 / (1/5 + 3/5 * x)) -
        9/25 * (-1 / (1 - x) - 1 / x)) x := by
  have hy0 : (0 : ℝ) < 1/5 + 3/5 * x := by linarith
  have hy1 : (0 : ℝ) < 1 - (1/5 + 3/5 * x) := by linarith
  have hA := ((hasDerivAt_lin x).const_sub (1 : ℝ)).log hy1.ne'
  have hB := (hasDerivAt_lin x).log hy0.ne'
  have hC := ((hasDerivAt_id' (x := x)).const_sub (1 : ℝ)).log (sub_pos.2 h1).ne'
  have hD := Real.hasDerivAt_log h0.ne'
  exact (((hA.fun_sub hB).const_mul (3/5 : ℝ)).fun_sub
    ((hC.fun_sub hD).const_mul (9/25 : ℝ))).congr_deriv (by ring)

/-- The second derivative of `g` is nonnegative on `(0, 1)`:
it is `9/25 (1/(x (1 - x)) − 1/(y (1 − y)))` with `y = 1/5 + 3/5 x`, and
`y (1 − y) − x (1 − x) = 16/25 (x − 1/2)² ≥ 0`. -/
theorem g2_nonneg {x : ℝ} (h0 : 0 < x) (h1 : x < 1) :
    0 ≤ 3/5 * (-(3/5) / (1 - (1/5 + 3/5 * x)) - 3/5 / (1/5 + 3/5 * x)) -
        9/25 * (-1 / (1 - x) - 1 / x) := by
  have hx1 : 0 < 1 - x := by linarith
  have hy0 : (0 : ℝ) < 1/5 + 3/5 * x := by linarith
  have hy1 : (0 : ℝ) < 1 - (1/5 + 3/5 * x) := by linarith
  have e1 := one_div_add_one_div_one_sub h0 hx1
  have e2 := one_div_add_one_div_one_sub hy0 hy1
  have hxy : x * (1 - x) ≤ (1/5 + 3/5 * x) * (1 - (1/5 + 3/5 * x)) := by
    nlinarith [sq_nonneg (x - 1/2)]
  have hle := one_div_le_one_div_of_le (mul_pos h0 hx1) hxy
  have expand : 3/5 * (-(3/5) / (1 - (1/5 + 3/5 * x)) - 3/5 / (1/5 + 3/5 * x)) -
        9/25 * (-1 / (1 - x) - 1 / x) =
      9/25 * ((1 / x + 1 / (1 - x)) - (1 / (1/5 + 3/5 * x) + 1 / (1 - (1/5 + 3/5 * x)))) := by
    ring
  rw [expand, e1, e2]
  exact mul_nonneg (by norm_num) (sub_nonneg.2 hle)

end BscAux

theorem convexOn_g :
    ConvexOn ℝ (Set.Icc 0 1) (fun x : ℝ => binEntropy (1/5 + 3/5 * x) - 9/25 * binEntropy x) := by
  refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc 0 1)
    (f' := fun x => 3/5 * (log (1 - (1/5 + 3/5 * x)) - log (1/5 + 3/5 * x)) -
      9/25 * (log (1 - x) - log x))
    (f'' := fun x => 3/5 * (-(3/5) / (1 - (1/5 + 3/5 * x)) - 3/5 / (1/5 + 3/5 * x)) -
      9/25 * (-1 / (1 - x) - 1 / x))
    (Continuous.continuousOn (by fun_prop)) (fun x hx => ?_) (fun x hx => ?_) (fun x hx => ?_)
  · rw [interior_Icc] at hx
    exact (BscAux.hasDerivAt_g hx.1 hx.2).hasDerivWithinAt
  · rw [interior_Icc] at hx
    exact (BscAux.hasDerivAt_g1 hx.1 hx.2).hasDerivWithinAt
  · rw [interior_Icc] at hx
    exact BscAux.g2_nonneg hx.1 hx.2

theorem sdpi {ι : Type*} (s : Finset ι) (p x : ι → ℝ) (hp : ∀ i ∈ s, 0 ≤ p i)
    (hp1 : ∑ i ∈ s, p i = 1) (hx : ∀ i ∈ s, x i ∈ Set.Icc (0 : ℝ) 1) :
    binEntropy (1/5 + 3/5 * ∑ i ∈ s, p i * x i) - ∑ i ∈ s, p i * binEntropy (1/5 + 3/5 * x i) ≤
      9/25 * (binEntropy (∑ i ∈ s, p i * x i) - ∑ i ∈ s, p i * binEntropy (x i)) := by
  have J : binEntropy (1/5 + 3/5 * ∑ i ∈ s, p i * x i) -
        9/25 * binEntropy (∑ i ∈ s, p i * x i) ≤
      ∑ i ∈ s, p i * (binEntropy (1/5 + 3/5 * x i) - 9/25 * binEntropy (x i)) := by
    simpa only [smul_eq_mul] using convexOn_g.map_sum_le hp hp1 hx
  have e : ∑ i ∈ s, p i * (binEntropy (1/5 + 3/5 * x i) - 9/25 * binEntropy (x i)) =
      ∑ i ∈ s, p i * binEntropy (1/5 + 3/5 * x i) - 9/25 * ∑ i ∈ s, p i * binEntropy (x i) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  linarith

end E18
