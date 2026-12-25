module

public import E18.Bridge
public import E18.Protocol
public import E18.Fano
public import E18.Intrinsic

/-!
# Bound information exists (Vienna problem 47)

For Pauwels, Gisin and Renner's distribution `Pv`:
* no positive secret-key rate (`no_key`);
* positive intrinsic information (`intrinsicInfo_pos`, in `Intrinsic`).

Proof of `no_key`. Suppose a discussion makes a key of `log L = ⌊r n⌋ log 2` nats with error and
secrecy at most 1/8. Let `H` be the record, `Zⁿ` Eve's symbols and `Jⁿ` the auxiliary symbols.
* Secrecy: `H(K|Zⁿ,H) ≥ (7/8) log L − log 2` (`tv_le`, `condEnt_ge`).
* Less noisy: `H(K|Zⁿ,H) ≤ H(K|Jⁿ,H)` (`tensorize`).
* Independence: `H(K|Jⁿ,H) = H(K|Kb,Jⁿ,H) ≤ H(K|Kb)` (`condIndep`, `condEnt_mono'`).
* Correctness: `H(K|Kb) ≤ (1/8) log L + log 2` (`err_le`, `fano`).
So `(3/4) log L ≤ 2 log 2`, which fails once `⌊r n⌋ ≥ 3`.
-/

open Real Filter

@[expose] public noncomputable section
namespace E18

/-- `Pv` gives no positive secret-key rate. -/
theorem no_key (r : ℝ) (hr : 0 < r) : ¬ secretRate Pv r := by
  intro hs
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hs (1/8) (by norm_num))
  obtain ⟨n, hnN, hn⟩ : ∃ n : ℕ, N ≤ n ∧ (3 : ℝ) ≤ r * n := by
    refine ⟨max N ⌈3 / r⌉₊, le_max_left _ _, ?_⟩
    have h1 : (3 / r : ℝ) ≤ ⌈3 / r⌉₊ := Nat.le_ceil _
    have h2 : ((⌈3 / r⌉₊ : ℕ) : ℝ) ≤ (max N ⌈3 / r⌉₊ : ℕ) := by exact_mod_cast le_max_right _ _
    have h3 := le_trans h1 h2
    rw [div_le_iff₀ hr] at h3
    linarith
  obtain ⟨D, herr, hsec⟩ := hN n hnN
  have hfl : 3 ≤ ⌊r * n⌋₊ := Nat.le_floor (by exact_mod_cast hn)
  have hlog : log (blockDim r n : ℝ) = ⌊r * n⌋₊ * log 2 := by
    simp [blockDim, Real.log_pow]
  have c1 := condEnt_ge (μ D) (K D) (fun ω => (Zv D ω, Hr D ω)) (tv_le D hsec)
  have f1 := fano (μ D) (K D) (Kb D) (err_le D herr)
  have p1 := condIndep D
  have m1 := condEnt_mono' (μ D) (K D) (Kb D) (fun ω => (Jv D ω, Hr D ω))
  have t1 : cmi (μ D) (K D) (Jv D) (Hr D) ≤ cmi (μ D) (K D) (Zv D) (Hr D) :=
    tensorize (w₀ D) (lat D) (keyA0 D) (rec0 D)
  unfold cmi at p1 t1
  beta_reduce at p1 t1 m1 c1 f1
  have hl2 : 0 < log 2 := log_pos (by norm_num)
  have key : (3 : ℝ) / 4 * log (blockDim r n : ℝ) ≤ 2 * log 2 := by linarith
  rw [hlog] at key
  have h3 : (3 : ℝ) ≤ ⌊r * n⌋₊ := by exact_mod_cast hfl
  have h4 : (3 : ℝ) * log 2 ≤ ⌊r * n⌋₊ * log 2 := mul_le_mul_of_nonneg_right h3 hl2.le
  linarith

/-- **Vienna problem 47.** Bound information exists: `Pv` has positive intrinsic information but
no positive secret-key rate. -/
theorem boundInformation_holds : boundInformation :=
  ⟨2, 2, 3, Pv, Pv_nonneg, Pv_sum, fun r hr => no_key r hr, intrinsicInfo_pos⟩

end E18
