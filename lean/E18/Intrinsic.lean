module

public import E18.Source

/-!
# Positive intrinsic information

For any channel `C` from Eve's symbol to a finite alphabet, `I(X;Y|Z̄) ≥ 10⁻⁹` nats, so
`intrinsicInfo Pv > 0` (`intrinsicInfo_pos`).

* **One term.** For `0 ≤ p, q ≤ M`: `p log(p/q) ≥ (p − q) + (p − q)²/(4M)` (`kl_term`). It follows
  from `log(p/q) = 2 log(√p/√q) ≥ 2(1 − √q/√p)`, which gives `p log(p/q) − p + q ≥ (√p − √q)²`,
  and `(p − q)² = (√p − √q)²(√p + √q)² ≤ 4M (√p − √q)²`.
* **A 2×2 table.** With `S` its total and `δ = q₀₀q₁₁ − q₀₁q₁₀`, each entry differs from the product
  of its marginals over `S` by `±δ/S`. Summing `kl_term` over the four entries, the linear parts
  cancel and the mutual information of the table is at least `δ²/S³` (`mi_four`).
* **One output `w`.** With `u = C 0 w + C 2 w`, `v = C 1 w + C 2 w` and `c = C 2 w`, the table is
  `(5u, 2(u + v); 2(u + v), 5v)/36`, so `δ = (4u − v)(4v − u)/1296` and `S = (u + v)/4`. When
  `9c > 2(u + v)` both factors of `δ` exceed `c/2`, and then `δ²/S³ ≥ (9c − 2(u + v))/10⁹`
  (`out_bound`); otherwise the right side is not positive.
* **All outputs.** Summing over `w`, `∑ (9c − 2(u + v)) = 9 − 2(2 + 2) = 1`.

This is a quantitative form of `not_explainedByEve`: an output with `X` and `Y` independent has
`δ = 0`, hence `9c ≤ 2(u + v)`, and the outputs cannot all be of that kind.
-/

open Real Finset

@[expose] public noncomputable section
namespace E18

namespace IntrinsicAux

/-- `p log(p/q) ≥ (p − q) + (p − q)²/(4M)` for `0 ≤ p, q ≤ M`, with `p = 0` when `q = 0`. -/
theorem kl_term {p q M : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpM : p ≤ M) (hqM : q ≤ M) (hM : 0 < M)
    (hpq : q = 0 → p = 0) : (p - q) ^ 2 / (4 * M) + (p - q) ≤ p * log (p / q) := by
  rcases eq_or_lt_of_le hq with hq0 | hqp
  · have hp0 := hpq hq0.symm
    rw [hp0, ← hq0]
    simp
  rcases eq_or_lt_of_le hp with hp0 | hpp
  · rw [← hp0]
    have h1 : q ^ 2 / (4 * M) ≤ q := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    simp only [zero_sub, even_two, Even.neg_pow, zero_mul]
    linarith
  obtain ⟨a, ha_def⟩ : ∃ a, a = √p := ⟨_, rfl⟩
  obtain ⟨b, hb_def⟩ : ∃ b, b = √q := ⟨_, rfl⟩
  have ha : 0 < a := ha_def ▸ Real.sqrt_pos.2 hpp
  have hb : 0 < b := hb_def ▸ Real.sqrt_pos.2 hqp
  have hpa : p = a ^ 2 := by rw [ha_def, Real.sq_sqrt hp]
  have hqb : q = b ^ 2 := by rw [hb_def, Real.sq_sqrt hq]
  subst hpa hqb
  have hlog : log (a ^ 2 / b ^ 2) = 2 * log (a / b) := by
    rw [← div_pow, Real.log_pow]
    push_cast
    ring
  have hl : 1 - b / a ≤ log (a / b) := by
    have := Real.one_sub_inv_le_log_of_pos (div_pos ha hb)
    rwa [inv_div] at this
  have hab : a * (b / a) = b := by rw [← mul_div_assoc, mul_div_cancel_left₀ b ha.ne']
  have key : 2 * a ^ 2 - 2 * (a * b) ≤ a ^ 2 * log (a ^ 2 / b ^ 2) := by
    rw [hlog]
    have h1 : a ^ 2 * (2 * (1 - b / a)) ≤ a ^ 2 * (2 * log (a / b)) :=
      mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg a)
    have h2 : a ^ 2 * (2 * (1 - b / a)) = 2 * a ^ 2 - 2 * (a * b) := by
      have : a ^ 2 * (2 * (1 - b / a)) = 2 * a ^ 2 - 2 * (a * (a * (b / a))) := by ring
      rw [this, hab]
    linarith
  have hsq : (a ^ 2 - b ^ 2) ^ 2 / (4 * M) ≤ (a - b) ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    have he : (a ^ 2 - b ^ 2) ^ 2 = (a - b) ^ 2 * (a + b) ^ 2 := by ring
    have h2 : (a + b) ^ 2 ≤ 4 * M := by nlinarith [sq_nonneg (a - b)]
    rw [he]
    exact mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
  nlinarith [hsq, key]

/-- The mutual information of a 2×2 table `(a, b; c, d)` with positive total `S` is at least
`(ad − bc)²/S³`. -/
theorem mi_four {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hS : 0 < a + b + (c + d)) :
    (a * d - b * c) ^ 2 / (a + b + (c + d)) ^ 3 ≤
      a * log (a * (a + b + (c + d)) / ((a + b) * (a + c))) +
        b * log (b * (a + b + (c + d)) / ((a + b) * (b + d))) +
      (c * log (c * (a + b + (c + d)) / ((c + d) * (a + c))) +
        d * log (d * (a + b + (c + d)) / ((c + d) * (b + d)))) := by
  set S := a + b + (c + d) with hSdef
  have hSne : S ≠ 0 := hS.ne'
  -- the products of the marginals, over `S`
  have qle : ∀ {x y : ℝ}, 0 ≤ x → 0 ≤ y → x ≤ S → y ≤ S → x * y / S ≤ S := by
    intro x y hx hy hxS hyS
    rw [div_le_iff₀ hS]
    nlinarith
  have zero_of : ∀ {p x y : ℝ}, p ≤ x → p ≤ y → 0 ≤ p → x * y / S = 0 → p = 0 := by
    intro p x y hpx hpy hp h
    rcases mul_eq_zero.1 ((div_eq_zero_iff.1 h).resolve_right hSne) with h | h <;> linarith
  have T00 := kl_term (p := a) (q := (a + b) * (a + c) / S) (M := S) ha (by positivity)
    (by linarith) (qle (by positivity) (by positivity) (by linarith) (by linarith)) hS
    (zero_of (by linarith) (by linarith) ha)
  have T01 := kl_term (p := b) (q := (a + b) * (b + d) / S) (M := S) hb (by positivity)
    (by linarith) (qle (by positivity) (by positivity) (by linarith) (by linarith)) hS
    (zero_of (by linarith) (by linarith) hb)
  have T10 := kl_term (p := c) (q := (c + d) * (a + c) / S) (M := S) hc (by positivity)
    (by linarith) (qle (by positivity) (by positivity) (by linarith) (by linarith)) hS
    (zero_of (by linarith) (by linarith) hc)
  have T11 := kl_term (p := d) (q := (c + d) * (b + d) / S) (M := S) hd (by positivity)
    (by linarith) (qle (by positivity) (by positivity) (by linarith) (by linarith)) hS
    (zero_of (by linarith) (by linarith) hd)
  rw [div_div_eq_mul_div] at T00 T01 T10 T11
  have e00 : a - (a + b) * (a + c) / S = (a * d - b * c) / S := by
    field_simp
    rw [hSdef]
    ring
  have e01 : b - (a + b) * (b + d) / S = -((a * d - b * c) / S) := by
    field_simp
    rw [hSdef]
    ring
  have e10 : c - (c + d) * (a + c) / S = -((a * d - b * c) / S) := by
    field_simp
    rw [hSdef]
    ring
  have e11 : d - (c + d) * (b + d) / S = (a * d - b * c) / S := by
    field_simp
    rw [hSdef]
    ring
  rw [e00] at T00
  rw [e01] at T01
  rw [e10] at T10
  rw [e11] at T11
  have hsum : (a * d - b * c) ^ 2 / S ^ 3 =
      4 * (((a * d - b * c) / S) ^ 2 / (4 * S)) := by
    field_simp
  have hneg : (-((a * d - b * c) / S)) ^ 2 = ((a * d - b * c) / S) ^ 2 := neg_sq _
  rw [hneg] at T01 T10
  linarith

/-- One output of Eve's channel: with `u = C 0 w + C 2 w`, `v = C 1 w + C 2 w` and `c = C 2 w`,
the term of `I(X;Y|Z̄)` at `w` is at least `(9c − 2(u + v))/10⁹`. -/
theorem out_bound {u v c : ℝ} (hc : 0 ≤ c) (hcu : c ≤ u) (hcv : c ≤ v) :
    (9 * c - 2 * (u + v)) / 10 ^ 9 ≤
      5 / 36 * u * log (5 / 36 * u * (5 / 36 * u + 2 / 36 * (u + v) +
          (2 / 36 * (u + v) + 5 / 36 * v)) /
          ((5 / 36 * u + 2 / 36 * (u + v)) * (5 / 36 * u + 2 / 36 * (u + v)))) +
        2 / 36 * (u + v) * log (2 / 36 * (u + v) * (5 / 36 * u + 2 / 36 * (u + v) +
          (2 / 36 * (u + v) + 5 / 36 * v)) /
          ((5 / 36 * u + 2 / 36 * (u + v)) * (2 / 36 * (u + v) + 5 / 36 * v))) +
      (2 / 36 * (u + v) * log (2 / 36 * (u + v) * (5 / 36 * u + 2 / 36 * (u + v) +
          (2 / 36 * (u + v) + 5 / 36 * v)) /
          ((2 / 36 * (u + v) + 5 / 36 * v) * (5 / 36 * u + 2 / 36 * (u + v)))) +
        5 / 36 * v * log (5 / 36 * v * (5 / 36 * u + 2 / 36 * (u + v) +
          (2 / 36 * (u + v) + 5 / 36 * v)) /
          ((2 / 36 * (u + v) + 5 / 36 * v) * (2 / 36 * (u + v) + 5 / 36 * v)))) := by
  have hu : 0 ≤ u := le_trans hc hcu
  have hv : 0 ≤ v := le_trans hc hcv
  rcases eq_or_lt_of_le (add_nonneg hu hv) with h0 | hpos
  · have hu0 : u = 0 := by linarith
    have hv0 : v = 0 := by linarith
    have hc0 : c = 0 := by linarith
    subst hu0 hv0 hc0
    norm_num
  have hS : 0 < 5 / 36 * u + 2 / 36 * (u + v) + (2 / 36 * (u + v) + 5 / 36 * v) := by
    linarith
  refine le_trans ?_ (mi_four (by positivity) (by positivity) (by positivity) (by positivity) hS)
  have hSv : 5 / 36 * u + 2 / 36 * (u + v) + (2 / 36 * (u + v) + 5 / 36 * v) = (u + v) / 4 := by
    ring
  have hdv : 5 / 36 * u * (5 / 36 * v) - 2 / 36 * (u + v) * (2 / 36 * (u + v)) =
      (4 * u - v) * (4 * v - u) / 1296 := by
    ring
  rw [hSv, hdv]
  by_cases hL : 9 * c - 2 * (u + v) ≤ 0
  · exact le_trans (div_nonpos_of_nonpos_of_nonneg hL (by norm_num)) (by positivity)
  replace hL := not_le.1 hL
  have h1 : c / 2 ≤ 4 * u - v := by linarith
  have h2 : c / 2 ≤ 4 * v - u := by linarith
  have h3 : u + v ≤ 9 * c / 2 := by linarith
  have hδ : c ^ 2 / 4 ≤ (4 * u - v) * (4 * v - u) := by
    have := mul_le_mul h1 h2 (by positivity) (by linarith)
    nlinarith [this]
  have hδ2 : (c ^ 2 / 4 / 1296) ^ 2 ≤ ((4 * u - v) * (4 * v - u) / 1296) ^ 2 := by
    have : c ^ 2 / 4 / 1296 ≤ (4 * u - v) * (4 * v - u) / 1296 := by
      exact div_le_div_of_nonneg_right hδ (by norm_num)
    exact pow_le_pow_left₀ (by positivity) this 2
  have hS3 : ((u + v) / 4) ^ 3 ≤ (9 * c / 8) ^ 3 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 3
  have hS3p : 0 < ((u + v) / 4) ^ 3 := by positivity
  rw [div_le_div_iff₀ (by norm_num) hS3p]
  have hcL : 9 * c - 2 * (u + v) ≤ 5 * c := by linarith
  calc (9 * c - 2 * (u + v)) * ((u + v) / 4) ^ 3
      ≤ 5 * c * (9 * c / 8) ^ 3 :=
        mul_le_mul hcL hS3 hS3p.le (by positivity)
    _ ≤ (c ^ 2 / 4 / 1296) ^ 2 * 10 ^ 9 := by
        have hc4 : 0 ≤ c ^ 4 := by positivity
        nlinarith [hc4]
    _ ≤ ((4 * u - v) * (4 * v - u) / 1296) ^ 2 * 10 ^ 9 :=
        mul_le_mul_of_nonneg_right hδ2 (by norm_num)

end IntrinsicAux

/-- For every channel of Eve, `I(X;Y|Z̄) ≥ 10⁻⁹` nats. -/
theorem condMutualInfo_ge {k : ℕ} (C : Fin 3 → Fin k → ℝ) (hC0 : ∀ e w, 0 ≤ C e w)
    (hC1 : ∀ e, ∑ w, C e w = 1) :
    1 / 10 ^ 9 ≤ condMutualInfo fun s t w => ∑ e, Pv s t e * C e w := by
  unfold condMutualInfo
  simp only [Fin.sum_univ_two, SourceAux.q00 (fun e => C e _), SourceAux.q01 (fun e => C e _),
    SourceAux.q10 (fun e => C e _), SourceAux.q11 (fun e => C e _)]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  have hw : ∀ w, (9 * C 2 w - 2 * ((C 0 w + C 2 w) + (C 1 w + C 2 w))) / 10 ^ 9 ≤ _ :=
    fun w => IntrinsicAux.out_bound (hC0 2 w) (by linarith [hC0 0 w]) (by linarith [hC0 1 w])
  refine le_trans ?_ (Finset.sum_le_sum fun w _ => hw w)
  rw [← Finset.sum_div]
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, hC1]
  norm_num

/-- `Pv` has positive intrinsic information. -/
theorem intrinsicInfo_pos : 0 < intrinsicInfo Pv := by
  have : Nonempty (Channel 3) :=
    ⟨⟨1, fun _ _ => 1, fun _ _ => zero_le_one, fun _ => by simp⟩⟩
  refine lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 10 ^ 9) (le_ciInf fun C => ?_)
  exact condMutualInfo_ge C.2.1 C.2.2.1 C.2.2.2

end E18
