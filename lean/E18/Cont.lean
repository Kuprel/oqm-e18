module

public import E18.Info

/-!
# A key close to uniform has nearly full conditional entropy

`tvU μ K E` is the total-variation distance between the law of `(K, E)` and the law in which `K` is
uniform on `Fin L` and independent of `E`. If it is at most `ε`, then
`H(K|E) ≥ (1 − ε) log L − log 2`.

Proof: for each value `e`, let `p` be the conditional law of `K` and `δ = Σ_k (p_k − 1/L)⁺`, so that
the mean of `δ` is `tvU`. With `m_k = min(p_k, 1/L)`, `p = (1 − δ)·m/(1 − δ) + δ·r` is a mixture,
so by concavity `H(p) ≥ (1 − δ) H(m/(1 − δ)) ≥ (1 − δ) log (L(1 − δ)) ≥ (1 − δ) log L − 1/e`, since
every entry of `m/(1 − δ)` is at most `1/(L(1 − δ))`. Average over `e` (`condEnt_eq_sum`) and use
`1/e ≤ log 2`.
-/

open Real Finset

@[expose] public noncomputable section
namespace E18

variable {Ω : Type*} [Fintype Ω] {β : Type*} [DecidableEq β]

/-- Distance of the law of `(K, E)` from "uniform `K`, independent of `E`". -/
def tvU (μ : FinProb Ω) {L : ℕ} (K : Ω → Fin L) (E : Ω → β) : ℝ :=
  ∑ e ∈ univ.image E, ∑ k, max (law μ (fun ω => (K ω, E ω)) (k, e) - law μ E e / L) 0

namespace ContAux

/-- `s log s ≥ -log 2` (from `log x ≤ x - 1` at `x = 1/(2s)` and `1/2 < log 2 < 1`). -/
theorem neg_log_two_le_mul_log {s : ℝ} (hs : 0 < s) : -log 2 ≤ s * log s := by
  have h2s : 0 < 2 * s := by linarith
  have h1 := Real.log_le_sub_one_of_pos (inv_pos.2 h2s)
  rw [Real.log_inv, Real.log_mul two_ne_zero hs.ne'] at h1
  have h5 := mul_le_mul_of_nonneg_left h1 hs.le
  have h6 : s * (2 * s)⁻¹ = 1 / 2 := by
    rw [mul_inv_rev, mul_inv_cancel_left₀ hs.ne', one_div]
  rw [mul_sub, h6, mul_one] at h5
  have h7 := Real.log_two_gt_d9
  have h8 := Real.log_two_lt_d9
  have h9 : 0 ≤ s * (1 - log 2) := mul_nonneg hs.le (by linarith)
  linarith

/-- The pointwise bound `negMulLog q ≥ min(q, 1/L) · log (s L)`, valid when
`q - 1/L ≤ 1 - s`. -/
theorem min_mul_log_le_negMulLog {L s q : ℝ} (hL : 1 ≤ L) (hs0 : 0 < s) (hs1 : s ≤ 1)
    (hq : 0 ≤ q) (hqs : q - 1 / L ≤ 1 - s) : min q (1 / L) * log (s * L) ≤ negMulLog q := by
  have hL0 : 0 < L := by linarith
  have hsL : 0 < s * L := mul_pos hs0 hL0
  rcases le_or_gt q (1 / L) with hqL | hqL
  · rw [min_eq_left hqL]
    rcases hq.eq_or_lt with h0 | hpos
    · rw [← h0]
      simp
    · have hLq : q * L ≤ 1 := (le_div_iff₀ hL0).1 hqL
      have h1 : s * L * q ≤ 1 := by
        have := mul_nonneg (sub_nonneg.2 hs1) (mul_nonneg hpos.le hL0.le)
        nlinarith
      have h2 : log (s * L * q) ≤ 0 := Real.log_nonpos (mul_pos hsL hpos).le h1
      rw [Real.log_mul hsL.ne' hpos.ne'] at h2
      have h3 := mul_le_mul_of_nonneg_left h2 hq
      have h4 : negMulLog q = -q * log q := rfl
      rw [h4]
      linarith
  · rw [min_eq_right hqL.le]
    have hδ : 0 < 1 - s := by linarith
    have hr0 : 0 ≤ (q - 1 / L) / (1 - s) := div_nonneg (by linarith) hδ.le
    have hr1 : (q - 1 / L) / (1 - s) ≤ 1 := (div_le_one₀ hδ).2 hqs
    have hx0 : 0 ≤ 1 / (s * L) := (one_div_pos.2 hsL).le
    have hconc := Real.concaveOn_negMulLog.2 (Set.mem_Ici.2 hx0) (Set.mem_Ici.2 hr0)
      hs0.le hδ.le (by ring)
    simp only [smul_eq_mul] at hconc
    have e2 : s * (1 / (s * L)) = 1 / L := by
      rw [mul_one_div, div_mul_cancel_left₀ hs0.ne', one_div]
    have e1 : s * (1 / (s * L)) + (1 - s) * ((q - 1 / L) / (1 - s)) = q := by
      rw [mul_div_cancel₀ _ hδ.ne', e2]
      ring
    rw [e1] at hconc
    have hval : s * negMulLog (1 / (s * L)) = 1 / L * log (s * L) := by
      have h5 : negMulLog (1 / (s * L)) = -(1 / (s * L)) * log (1 / (s * L)) := rfl
      have h6 : log (1 / (s * L)) = -log (s * L) := by rw [one_div, Real.log_inv]
      rw [h5, h6, ← e2]
      ring
    have hnr := Real.negMulLog_nonneg hr0 hr1
    have h7 := mul_nonneg hδ.le hnr
    linarith

/-- A probability vector `q` on `Fin L` has entropy at least `(1 - δ) log L - log 2`, where
`δ = Σ_k (q_k - 1/L)⁺`. -/
theorem entropy_ge {L : ℕ} (hL : 0 < L) (q : Fin L → ℝ) (hq0 : ∀ k, 0 ≤ q k)
    (hq1 : ∑ k, q k = 1) :
    (1 - ∑ k, max (q k - 1 / L) 0) * log L - log 2 ≤ ∑ k, negMulLog (q k) := by
  have h1L : (1 : ℕ) ≤ L := hL
  have hLr : (1 : ℝ) ≤ L := by exact_mod_cast h1L
  have hL0 : (0 : ℝ) < L := by linarith
  have hc : (0 : ℝ) < 1 / L := one_div_pos.2 hL0
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = ∑ k, max (q k - 1 / (L : ℝ)) 0 := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = ∑ k, min (q k) (1 / (L : ℝ)) := ⟨_, rfl⟩
  rw [← hδ]
  have hmin : ∀ k, min (q k) (1 / (L : ℝ)) + max (q k - 1 / (L : ℝ)) 0 = q k := by
    intro k
    rw [min_def, max_def]
    split_ifs <;> linarith
  have hsplit : s + δ = 1 := by
    rw [hs, hδ, ← Finset.sum_add_distrib]
    exact (Finset.sum_congr rfl fun k _ => hmin k).trans hq1
  have hδ0 : 0 ≤ δ := by
    rw [hδ]
    exact Finset.sum_nonneg fun k _ => le_max_right _ _
  have hs0 : 0 < s := by
    obtain ⟨k, hk⟩ : ∃ k, 0 < q k := by
      by_contra hne
      have : ∑ k, q k ≤ 0 := Finset.sum_nonpos fun k _ => le_of_not_gt fun h => hne ⟨k, h⟩
      linarith
    rw [hs]
    exact Finset.sum_pos' (fun k _ => le_min (hq0 k) hc.le) ⟨k, Finset.mem_univ _, lt_min hk hc⟩
  have hk : ∀ k, q k - 1 / (L : ℝ) ≤ 1 - s := by
    intro k
    have h1 : max (q k - 1 / (L : ℝ)) 0 ≤ δ := by
      rw [hδ]
      exact Finset.single_le_sum (f := fun j => max (q j - 1 / (L : ℝ)) 0)
        (fun j _ => le_max_right _ _) (Finset.mem_univ k)
    have h2 := le_max_left (q k - 1 / (L : ℝ)) 0
    linarith
  have h1 : (∑ k, min (q k) (1 / (L : ℝ))) * log (s * L) ≤ ∑ k, negMulLog (q k) := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun k _ =>
      min_mul_log_le_negMulLog hLr hs0 (by linarith) (hq0 k) (hk k)
  rw [← hs, Real.log_mul hs0.ne' hL0.ne'] at h1
  have h3 := neg_log_two_le_mul_log hs0
  have h4 : 1 - δ = s := by linarith
  rw [h4]
  linarith

/-- The same bound for unnormalized weights `a` of total `p`. -/
theorem entropy_ge_hom {L : ℕ} (hL : 0 < L) (a : Fin L → ℝ) (ha : ∀ k, 0 ≤ a k) (p : ℝ)
    (hp : ∑ k, a k = p) :
    (p - ∑ k, max (a k - p / L) 0) * log L - p * log 2 ≤ p * ∑ k, negMulLog (a k / p) := by
  have hp0 : 0 ≤ p := by
    rw [← hp]
    exact Finset.sum_nonneg fun k _ => ha k
  rcases hp0.eq_or_lt with h0 | hpos
  · have hz : ∀ k, a k = 0 := fun k =>
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ => ha k).1 (hp.trans h0.symm) k
        (Finset.mem_univ k)
    rw [← h0]
    simp [hz]
  · have hq1 : ∑ k, a k / p = 1 := by
      rw [← Finset.sum_div, hp, div_self hpos.ne']
    have hB : (1 - ∑ k, max (a k / p - 1 / L) 0) * log L - log 2 ≤
        ∑ k, negMulLog (a k / p) :=
      entropy_ge hL (fun k => a k / p) (fun k => div_nonneg (ha k) hpos.le) hq1
    have hmax : ∑ k, max (a k - p / L) 0 = p * ∑ k, max (a k / p - 1 / L) 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [mul_max_of_nonneg _ _ hpos.le, mul_zero, mul_sub, mul_div_cancel₀ _ hpos.ne',
        mul_one_div]
    rw [hmax]
    have h5 := mul_le_mul_of_nonneg_left hB hpos.le
    linarith

theorem law_pair_eq_zero (μ : FinProb Ω) {L : ℕ} (K : Ω → Fin L) (E : Ω → β) {k : Fin L}
    (hk : k ∉ univ.image K) (e : β) : law μ (fun ω => (K ω, E ω)) (k, e) = 0 := by
  apply law_eq_zero
  intro hmem
  apply hk
  obtain ⟨ω, -, hω⟩ := Finset.mem_image.1 hmem
  exact Finset.mem_image.2 ⟨ω, Finset.mem_univ _, congrArg Prod.fst hω⟩

/-- Summing out the first component, over all of `Fin L`. -/
theorem sum_law_fst (μ : FinProb Ω) {L : ℕ} (K : Ω → Fin L) (E : Ω → β) (e : β) :
    ∑ k, law μ (fun ω => (K ω, E ω)) (k, e) = law μ E e := by
  simp only [law]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [Finset.sum_eq_single (K ω)]
  · by_cases hE : E ω = e
    · rw [ite_eq_left hE, ite_eq_left (show (K ω, E ω) = (K ω, e) by rw [hE])]
    · rw [ite_eq_right hE,
        ite_eq_right (show (K ω, E ω) ≠ (K ω, e) from fun h => hE (congrArg Prod.snd h))]
  · intro k _ hk
    exact ite_eq_right fun h => hk (congrArg Prod.fst h).symm
  · intro h
    exact absurd (Finset.mem_univ _) h

end ContAux

theorem condEnt_ge (μ : FinProb Ω) {L : ℕ} (K : Ω → Fin L) (E : Ω → β) {ε : ℝ}
    (h : tvU μ K E ≤ ε) : (1 - ε) * log L - log 2 ≤ condEnt μ K E := by
  have hl2 : 0 < log 2 := Real.log_pos (by norm_num)
  rcases Nat.eq_zero_or_pos L with hL | hL
  · have h0 : (L : ℝ) = 0 := by exact_mod_cast hL
    rw [h0, Real.log_zero, mul_zero, zero_sub]
    linarith [condEnt_nonneg μ K E]
  · have hper : ∀ e ∈ univ.image E,
        (law μ E e - ∑ k, max (law μ (fun ω => (K ω, E ω)) (k, e) - law μ E e / L) 0) *
          log L - law μ E e * log 2 ≤
        law μ E e * ∑ k ∈ univ.image K,
          negMulLog (law μ (fun ω => (K ω, E ω)) (k, e) / law μ E e) := by
      intro e _
      have hext : ∑ k ∈ univ.image K,
            negMulLog (law μ (fun ω => (K ω, E ω)) (k, e) / law μ E e) =
          ∑ k, negMulLog (law μ (fun ω => (K ω, E ω)) (k, e) / law μ E e) := by
        apply Finset.sum_subset (Finset.subset_univ _)
        intro k _ hk
        rw [ContAux.law_pair_eq_zero μ K E hk e, zero_div, Real.negMulLog_zero]
      rw [hext]
      exact ContAux.entropy_ge_hom hL (fun k => law μ (fun ω => (K ω, E ω)) (k, e))
        (fun k => law_nonneg _ _ _) _ (ContAux.sum_law_fst μ K E e)
    have hsum := Finset.sum_le_sum hper
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul, Finset.sum_sub_distrib,
      sum_law] at hsum
    rw [condEnt_eq_sum]
    have h2 : (1 - ε) * log L ≤ (1 - tvU μ K E) * log L :=
      mul_le_mul_of_nonneg_right (by linarith) (Real.log_natCast_nonneg L)
    unfold tvU at h2
    linarith

end E18
