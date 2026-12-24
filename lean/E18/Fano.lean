module

public import E18.Info

/-!
# Fano's inequality

If `X` and `Y` take values in `Fin L` and differ with probability at most `ε`, then
`H(X|Y) ≤ ε log L + log 2`. Proof: `H(X|Y)` is the mean over `y` of the entropy of the conditional
law `q` of `X` given `Y = y` (`condEnt_eq_sum`), and a law `q` on `Fin L` has
`H(q) ≤ h(q_y) + (1 − q_y) log (L − 1) ≤ log 2 + (1 − q_y) log L` (concavity of `negMulLog` on the
other `L − 1` points).
-/

open Real Finset

@[expose] public noncomputable section
namespace E18

variable {Ω : Type*} [Fintype Ω]

theorem fano (μ : FinProb Ω) {L : ℕ} (X Y : Ω → Fin L) {ε : ℝ}
    (h : (∑ ω, if X ω = Y ω then 0 else μ.w ω) ≤ ε) :
    condEnt μ X Y ≤ ε * log L + log 2 := by
  -- `Ω` is nonempty, so `Fin L` is inhabited and `L ≥ 1`.
  obtain ⟨ω₀, -⟩ : (univ : Finset Ω).Nonempty := by
    rcases Finset.eq_empty_or_nonempty (univ : Finset Ω) with he | he
    · have h1 := μ.sum_one
      rw [he, Finset.sum_empty] at h1
      exact absurd h1 zero_ne_one
    · exact he
  have hLn : 0 < L := lt_of_le_of_lt (Nat.zero_le _) (X ω₀).isLt
  have hL : (0 : ℝ) < L := Nat.cast_pos.2 hLn
  have hL0 : (L : ℝ) ≠ 0 := hL.ne'
  have hlogL : 0 ≤ log (L : ℝ) := Real.log_nonneg (Nat.one_le_cast.2 hLn)
  -- The guess for `X` given `Y = b`: `b` with weight `1/2`, every other value `1/(2L)`.
  obtain ⟨c, hc⟩ : ∃ c : Fin L → Fin L → ℝ,
      ∀ a b, c a b = if a = b then 1 / 2 else 1 / (2 * (L : ℝ)) :=
    ⟨fun a b => if a = b then 1 / 2 else 1 / (2 * (L : ℝ)), fun _ _ => rfl⟩
  have hcpos : ∀ a b, 0 < c a b := by
    intro a b
    rw [hc]
    by_cases hab : a = b
    · rw [ite_eq_left hab]
      norm_num
    · rw [ite_eq_right hab]
      exact one_div_pos.2 (mul_pos two_pos hL)
  have hcsum : ∀ b, ∑ a, c a b ≤ 1 := by
    intro b
    have h2 : (0 : ℝ) ≤ 1 / (2 * (L : ℝ)) := (one_div_pos.2 (mul_pos two_pos hL)).le
    have h1 : ∀ a, c a b ≤ (if a = b then 1 / 2 else 0) + 1 / (2 * (L : ℝ)) := by
      intro a
      rw [hc]
      by_cases hab : a = b
      · rw [ite_eq_left hab, ite_eq_left hab]
        linarith
      · rw [ite_eq_right hab, ite_eq_right hab]
        linarith
    have e : (L : ℝ) * (1 / (2 * (L : ℝ))) = 1 / 2 := by
      have e1 : (L : ℝ) * (1 / (2 * (L : ℝ))) = L / L * (1 / 2) := by ring
      rw [e1, div_self hL0, one_mul]
    calc ∑ a, c a b ≤ ∑ a, ((if a = b then 1 / 2 else 0) + 1 / (2 * (L : ℝ))) :=
          Finset.sum_le_sum (fun a _ => h1 a)
      _ = 1 := by
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ b),
            Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, e]
          norm_num
  -- Gibbs' inequality for `(X, Y)` against `r (a, b) = p(b) c(a, b)`.
  obtain ⟨r, hr⟩ : ∃ r : Fin L × Fin L → ℝ, ∀ a b, r (a, b) = law μ Y b * c a b :=
    ⟨fun t => law μ Y t.2 * c t.1 t.2, fun _ _ => rfl⟩
  have hr0 : ∀ t, 0 ≤ r t := by
    rintro ⟨a, b⟩
    rw [hr]
    exact mul_nonneg (law_nonneg μ Y b) (hcpos a b).le
  have hrpos : ∀ ω, 0 < μ.w ω → 0 < r (X ω, Y ω) := by
    intro ω hω
    rw [hr]
    exact mul_pos (law_pos μ Y hω) (hcpos (X ω) (Y ω))
  have hsum : ∑ t ∈ univ.image (fun ω => (X ω, Y ω)), r t ≤ 1 := by
    calc ∑ t ∈ univ.image (fun ω => (X ω, Y ω)), r t
        ≤ ∑ t ∈ (univ : Finset (Fin L)) ×ˢ univ.image Y, r t := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun t _ _ => hr0 t)
          intro t ht
          obtain ⟨ω, -, rfl⟩ := Finset.mem_image.1 ht
          exact Finset.mem_product.2 ⟨Finset.mem_univ _,
            Finset.mem_image_of_mem Y (Finset.mem_univ ω)⟩
      _ = ∑ b ∈ univ.image Y, ∑ a, r (a, b) := by
          rw [Finset.sum_product_right]
      _ = ∑ b ∈ univ.image Y, law μ Y b * ∑ a, c a b := by
          refine Finset.sum_congr rfl (fun b _ => ?_)
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun a _ => hr a b)
      _ ≤ ∑ b ∈ univ.image Y, law μ Y b * 1 :=
          Finset.sum_le_sum (fun b _ => mul_le_mul_of_nonneg_left (hcsum b) (law_nonneg μ Y b))
      _ = 1 := by
          simp only [mul_one]
          exact sum_law μ Y
  have hg : ent μ (fun ω => (X ω, Y ω)) ≤ -∑ ω, μ.w ω * log (r (X ω, Y ω)) :=
    gibbs μ (fun ω => (X ω, Y ω)) r hr0 hrpos hsum
  -- `−log r(X, Y) = −log p(Y) + log 2 + [X ≠ Y] log L` wherever the weight is positive.
  have hsplit : ∀ ω, μ.w ω * log (r (X ω, Y ω)) =
      μ.w ω * log (law μ Y (Y ω)) + μ.w ω * log (c (X ω) (Y ω)) := by
    intro ω
    rcases (μ.nonneg ω).eq_or_lt with h0 | hpos
    · rw [← h0]
      ring
    · rw [hr, Real.log_mul (law_pos μ Y hpos).ne' (hcpos (X ω) (Y ω)).ne']
      ring
  have hpt : ∀ ω, -(μ.w ω * log (c (X ω) (Y ω))) =
      μ.w ω * log 2 + (if X ω = Y ω then 0 else μ.w ω) * log L := by
    intro ω
    rw [hc]
    by_cases hxy : X ω = Y ω
    · rw [ite_eq_left hxy, ite_eq_left hxy, one_div, Real.log_inv]
      ring
    · rw [ite_eq_right hxy, ite_eq_right hxy, one_div, Real.log_inv, Real.log_mul two_ne_zero hL0]
      ring
  have hS : ∑ ω, μ.w ω * log (r (X ω, Y ω)) =
      ∑ ω, μ.w ω * log (law μ Y (Y ω)) + ∑ ω, μ.w ω * log (c (X ω) (Y ω)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun ω _ => hsplit ω)
  have hC : -∑ ω, μ.w ω * log (c (X ω) (Y ω)) =
      log 2 + (∑ ω, if X ω = Y ω then 0 else μ.w ω) * log L := by
    rw [← Finset.sum_neg_distrib, Finset.sum_congr rfl (fun ω _ => hpt ω),
      Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, μ.sum_one, one_mul]
  have hE : ent μ Y = -∑ ω, μ.w ω * log (law μ Y (Y ω)) := ent_eq_pointwise μ Y
  have hεL : (∑ ω, if X ω = Y ω then 0 else μ.w ω) * log L ≤ ε * log L :=
    mul_le_mul_of_nonneg_right h hlogL
  unfold condEnt
  linarith

end E18
