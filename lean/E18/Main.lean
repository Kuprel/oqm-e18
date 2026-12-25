module

public import E18.Bridge
public import E18.Protocol
public import E18.Fano
public import E18.Intrinsic
public import E18.IntrinsicGen
public import E18.Reduce
public import E18.Weak
public import E18.Form

/-!
# Bound information exists (Vienna problem 47)

For Pauwels, Gisin and Renner's distribution `Pv` (the statement's `tableI`):
* no positive secret-key rate under distance-based secrecy (`no_key`, carried from discussions with
  finite coins to protocols with arbitrary private randomness by `secretRateFin_of`);
* none under weak mutual-information secrecy (`no_key_weak`), hence none under strong
  mutual-information secrecy (`weak_of_strong`);
* positive intrinsic information over channels to finite alphabets (`intrinsicInfo_pos`) and to
  arbitrary measurable spaces (`intrinsicInfoGen_pos`);
* positive information of formation, from `intrinsicInfo_le_formationCost` (`Form`): the intrinsic
  information bounds the information of formation from below.

Proof of `no_key`. Suppose a discussion makes a key in `Fin L` with error and secrecy at most
`ε ≤ 1/8`. Let `H` be the record, `Zⁿ` Eve's symbols and `Jⁿ` the auxiliary symbols.
* Secrecy: `H(K|Zⁿ,H) ≥ (1 − ε) log L − log 2` (`tv_le`, `condEnt_ge`).
* Less noisy: `H(K|Zⁿ,H) ≤ H(K|Jⁿ,H)` (`tensorize`).
* Independence: `H(K|Jⁿ,H) = H(K|Kb,Jⁿ,H) ≤ H(K|Kb)` (`condIndep`, `condEnt_mono'`).
* Correctness: `H(K|Kb) ≤ ε log L + log 2` (`err_le`, `fano`).
So `(3/4) log L ≤ 2 log 2`, which fails once `log₂ L ≥ n (r − ε) ≥ 3`.

Proof of `no_key_weak`. Under weak secrecy with defect `ε n`, `H(K|Zⁿ,H) = H(K) − I(K;Zⁿ,H) ≥
log L − 2 ε n`, and the last three steps above, with `fano_sharp` for `fano`, give
`(1 − ε) log L ≤ 2 ε n − ε log t − log (1 − t)` (`weak_bound`). Take `ε = s²` and `t = s` with `s`
small: the right side is at most `2 n s² + 3 s ≤ 4 n s`, while `log L ≥ n (r − ε) log 2`, so the
inequality fails for every `n ≥ 1`, not only for large `n`.
-/

open Real Filter

universe u

@[expose] public noncomputable section
namespace E18

/-- `Pv` gives no positive secret-key rate, for discussions with finite coins. -/
theorem no_key (r : ℝ) (hr : 0 < r) : ¬ secretRateFin Pv r := by
  intro hs
  have hl2 : 0 < log 2 := log_pos (by norm_num)
  set ε : ℝ := min (1 / 8) (r / 2) with hεdef
  have hε : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε1 : ε ≤ 1 / 8 := min_le_left _ _
  have hε2 : ε ≤ r / 2 := min_le_right _ _
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hs ε hε)
  obtain ⟨n, hnN, hn⟩ : ∃ n : ℕ, N ≤ n ∧ (6 : ℝ) ≤ r * n := by
    refine ⟨max N ⌈6 / r⌉₊, le_max_left _ _, ?_⟩
    have h1 : (6 / r : ℝ) ≤ ⌈6 / r⌉₊ := Nat.le_ceil _
    have h2 : ((⌈6 / r⌉₊ : ℕ) : ℝ) ≤ (max N ⌈6 / r⌉₊ : ℕ) := by exact_mod_cast le_max_right _ _
    have h3 := le_trans h1 h2
    rw [div_le_iff₀ hr] at h3
    linarith
  obtain ⟨L, D, hL, herr, hsec⟩ := hN n hnN
  have c1 := condEnt_ge (μ D) (K D) (fun ω => (Zv D ω, Hr D ω)) (tv_le D hsec)
  have f1 := fano (μ D) (K D) (Kb D) (err_le D herr)
  have p1 := condIndep D
  have m1 := condEnt_mono' (μ D) (K D) (Kb D) (fun ω => (Jv D ω, Hr D ω))
  have t1 : cmi (μ D) (K D) (Jv D) (Hr D) ≤ cmi (μ D) (K D) (Zv D) (Hr D) :=
    tensorize (w₀ D) (lat D) (keyA0 D) (rec0 D)
  unfold cmi at p1 t1
  beta_reduce at p1 t1 m1 c1 f1
  have key : (1 - 2 * ε) * log (L : ℝ) ≤ 2 * log 2 := by linarith
  have hL' : (n : ℝ) * (r - ε) * log 2 ≤ log L := by
    rw [Real.logb, le_div_iff₀ hl2] at hL
    exact hL
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hA : (n : ℝ) * (r / 2) * log 2 ≤ log L :=
    le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hn0) hl2.le)
      hL'
  have h3 : 3 * log 2 ≤ (n : ℝ) * (r / 2) * log 2 :=
    mul_le_mul_of_nonneg_right (by linarith) hl2.le
  have hL0 : 0 ≤ log (L : ℝ) := by linarith
  have h4 : 3 / 4 * log (L : ℝ) ≤ (1 - 2 * ε) * log L :=
    mul_le_mul_of_nonneg_right (by linarith) hL0
  linarith

/-- `Pv` gives no positive secret-key rate under weak mutual-information secrecy, at any block
length. -/
theorem no_key_weak (r : ℝ) (hr : 0 < r) : ¬ weakSecretRate.{u} Pv r := by
  intro hs
  have hl2 : 1 / 2 < log 2 := by
    have := Real.log_two_gt_d9
    linarith
  set s : ℝ := min (1 / 2) (r / 100) with hsdef
  have hs0 : 0 < s := lt_min (by norm_num) (by positivity)
  have hs1 : s ≤ 1 / 2 := min_le_left _ _
  have hs2 : s ≤ r / 100 := min_le_right _ _
  have hss : s * s ≤ s / 2 := by nlinarith
  obtain ⟨n, hn, L, D, hL, herr, hH, hI⟩ := hs (s * s) (by positivity)
  rw [Protocol.err, mean_toDisc] at herr
  rw [keyEnt_toDisc] at hH
  rw [keyLeak_toDisc] at hI
  have hb := weak_bound (ReduceAux.toDisc D) hs0 (by linarith) herr hH hI
  -- `−s² log s ≤ s` and `−log (1 − s) ≤ 2 s`.
  have hlogs : 1 - s⁻¹ ≤ log s := Real.one_sub_inv_le_log_of_pos hs0
  have e1 : s * s * (1 - s⁻¹) = s * s - s := by
    field_simp
  have h1 : s * s * (1 - s⁻¹) ≤ s * s * log s :=
    mul_le_mul_of_nonneg_left hlogs (by positivity)
  have hlog1 : 1 - (1 - s)⁻¹ ≤ log (1 - s) := Real.one_sub_inv_le_log_of_pos (by linarith)
  have hinv : (1 - s)⁻¹ ≤ 1 + 2 * s := by
    rw [inv_le_iff_one_le_mul₀ (by linarith)]
    nlinarith
  -- `log L ≥ n (r − s²) log 2`.
  have hL' : (n : ℝ) * (r - s * s) * log 2 ≤ log L := by
    rw [Real.logb, le_div_iff₀ (by linarith)] at hL
    exact hL
  have hN : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hrs : r / 2 ≤ r - s * s := by linarith
  have hA1 : (n : ℝ) * (r / 2) ≤ (n : ℝ) * (r - s * s) :=
    mul_le_mul_of_nonneg_left hrs (by linarith)
  have hA2 : (n : ℝ) * (r / 2) * (1 / 2) ≤ (n : ℝ) * (r - s * s) * log 2 :=
    mul_le_mul hA1 hl2.le (by norm_num) (mul_nonneg (by linarith) (by linarith))
  have hA : (n : ℝ) * (r / 2) * (1 / 2) ≤ log L := hA2.trans hL'
  have hL0 : 0 ≤ log (L : ℝ) := le_trans (by positivity) hA
  have hB : 3 / 4 * log (L : ℝ) ≤ (1 - s * s) * log L :=
    mul_le_mul_of_nonneg_right (by linarith) hL0
  have h2 : 2 * (n * (s * s)) ≤ (n : ℝ) * s := by
    have := mul_le_mul_of_nonneg_left hss (by linarith : (0 : ℝ) ≤ n)
    linarith
  have h3 : 3 * s ≤ 3 * ((n : ℝ) * s) := by nlinarith
  have h4 : (n : ℝ) * s ≤ (n : ℝ) * (r / 100) := mul_le_mul_of_nonneg_left hs2 (by linarith)
  have h5 : 0 < (n : ℝ) * r := by positivity
  have h6 : 0 < s * s := mul_pos hs0 hs0
  linarith

/-- Strong mutual-information secrecy implies weak secrecy. -/
theorem weak_of_strong {x y z : ℕ} {P : Fin x → Fin y → Fin z → ℝ} {r : ℝ}
    (h : strongSecretRate.{u} P r) : weakSecretRate.{u} P r := by
  intro ε hε
  obtain ⟨n, hn, hn1⟩ := ((h ε hε).and (eventually_ge_atTop 1)).exists
  obtain ⟨L, D, h1, h2, h3, h4⟩ := hn
  have hle : ε ≤ n * ε := le_mul_of_one_le_left hε.le (by exact_mod_cast hn1)
  exact ⟨n, by omega, L, D, h1, h2, h3.trans hle, h4.trans hle⟩

theorem tableI_eq_Pv : tableI = Pv := rfl

/-- **Theorem 1 of Pauwels, Gisin and Renner.** The distribution of their Table I has no positive
secret-key rate under distance-based, strong and weak secrecy, but positive intrinsic information,
over channels to finite alphabets and to arbitrary measurable spaces, and positive information of
formation. -/
theorem tableI_isBoundInformation : IsBoundInformation.{u} tableI := by
  rw [tableI_eq_Pv]
  have hform : 0 < formationCost.{u} Pv := by
    have h := intrinsicInfo_le_formationCost.{u} Pv Pv_nonneg Pv_sum
    have h2 : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
    by_contra hle
    rw [not_lt] at hle
    have := mul_nonpos_of_nonneg_of_nonpos h2.le hle
    linarith [intrinsicInfo_pos]
  exact ⟨Pv_nonneg, Pv_sum, fun r hr h => no_key r hr (secretRateFin_of h),
    fun r hr h => no_key_weak r hr (weak_of_strong h), fun r hr => no_key_weak r hr,
    intrinsicInfo_pos, intrinsicInfoGen_pos, hform⟩

/-- **Vienna problem 47.** Bound information exists. -/
theorem boundInformation_holds : boundInformation.{u} :=
  ⟨2, 2, 3, tableI, tableI_isBoundInformation⟩

end E18
