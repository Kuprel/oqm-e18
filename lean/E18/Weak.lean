module

public import E18.Bridge
public import E18.Protocol
public import E18.Fano

/-!
# No key under mutual-information secrecy

For a discussion about `n` samples of `Pv` with keys in `Fin L`, let `H` be the record and `Zⁿ`
Eve's symbols.
* `ent_eq`: the expression of `Protocol.keyEnt` is the entropy `H(K)` of Alice's key.
* `leak_eq`: the expression of `Protocol.keyLeak` is `H(K) − H(K|Zⁿ,H)`.
* `fano_sharp`: Fano's inequality `H(X|Y) ≤ ε (log L − log t) − log (1 − t)` for any `0 < t < 1`;
  `fano` is the case `t = 1/2`. With `t` small the constant term is small, which matters when the
  block length `n` is not large.
* `chain`: if the keys differ with probability at most `ε`, then
  `H(K|Zⁿ,H) ≤ ε (log L − log t) − log (1 − t)`, by the less-noisy comparison, the rectangle
  property and `fano_sharp`, as in `no_key`.
So `log L − H(K) ≤ δ` and `I(K;Zⁿ,H) ≤ δ` give `(1 − ε) log L ≤ 2δ − ε log t − log (1 − t)`
(`weak_bound`), which needs no continuity bound: the mutual-information criteria give `H(K|Zⁿ,H)`
directly.
-/

open Real Finset

@[expose] public noncomputable section
namespace E18

/-- Fano's inequality with a free weight `t` on a wrong guess: if `X ≠ Y` with probability at most
`ε`, then `H(X|Y) ≤ ε (log L − log t) − log (1 − t)`. The guess for `X` given `Y = b` puts weight
`1 − t` on `b` and `t / L` on every value. -/
theorem fano_sharp {Ω : Type*} [Fintype Ω] (μ : FinProb Ω) {L : ℕ} (X Y : Ω → Fin L) {ε t : ℝ}
    (ht0 : 0 < t) (ht1 : t < 1) (h : (∑ ω, if X ω = Y ω then 0 else μ.w ω) ≤ ε) :
    condEnt μ X Y ≤ ε * (log L - log t) - log (1 - t) := by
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
  have h1t : 0 < 1 - t := by linarith
  have htL : 0 < t / L := div_pos ht0 hL
  obtain ⟨c, hc⟩ : ∃ c : Fin L → Fin L → ℝ, ∀ a b, c a b = if a = b then 1 - t else t / L :=
    ⟨fun a b => if a = b then 1 - t else t / L, fun _ _ => rfl⟩
  have hcpos : ∀ a b, 0 < c a b := by
    intro a b
    rw [hc]
    split_ifs
    · exact h1t
    · exact htL
  have hcsum : ∀ b, ∑ a, c a b ≤ 1 := by
    intro b
    have h1 : ∀ a, c a b ≤ (if a = b then 1 - t else 0) + t / L := by
      intro a
      rw [hc]
      split_ifs
      · linarith
      · linarith
    have e : (L : ℝ) * (t / L) = t := by field_simp
    calc ∑ a, c a b ≤ ∑ a, ((if a = b then 1 - t else 0) + t / L) :=
          Finset.sum_le_sum (fun a _ => h1 a)
      _ = 1 := by
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ b),
            Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, e]
          ring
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
  have hsplit : ∀ ω, μ.w ω * log (r (X ω, Y ω)) =
      μ.w ω * log (law μ Y (Y ω)) + μ.w ω * log (c (X ω) (Y ω)) := by
    intro ω
    rcases (μ.nonneg ω).eq_or_lt with h0 | hpos
    · rw [← h0]
      ring
    · rw [hr, Real.log_mul (law_pos μ Y hpos).ne' (hcpos (X ω) (Y ω)).ne']
      ring
  -- `−log c(X, Y)` is `−log (1 − t)` where `X = Y` and `log L − log t` where `X ≠ Y`.
  have hpt : ∀ ω, -(μ.w ω * log (c (X ω) (Y ω))) =
      (μ.w ω - (if X ω = Y ω then 0 else μ.w ω)) * (-log (1 - t)) +
        (if X ω = Y ω then 0 else μ.w ω) * (log L - log t) := by
    intro ω
    rw [hc]
    split_ifs
    · ring
    · rw [Real.log_div ht0.ne' hL0]
      ring
  have hS : ∑ ω, μ.w ω * log (r (X ω, Y ω)) =
      ∑ ω, μ.w ω * log (law μ Y (Y ω)) + ∑ ω, μ.w ω * log (c (X ω) (Y ω)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun ω _ => hsplit ω)
  have hC : -∑ ω, μ.w ω * log (c (X ω) (Y ω)) =
      (1 - ∑ ω, (if X ω = Y ω then 0 else μ.w ω)) * (-log (1 - t)) +
        (∑ ω, if X ω = Y ω then 0 else μ.w ω) * (log L - log t) := by
    rw [← Finset.sum_neg_distrib, Finset.sum_congr rfl (fun ω _ => hpt ω),
      Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, Finset.sum_sub_distrib,
      μ.sum_one]
  have hE : ent μ Y = -∑ ω, μ.w ω * log (law μ Y (Y ω)) := ent_eq_pointwise μ Y
  have hp0 : 0 ≤ ∑ ω, (if X ω = Y ω then 0 else μ.w ω) := by
    refine Finset.sum_nonneg fun ω _ => ?_
    split_ifs
    · exact le_rfl
    · exact μ.nonneg ω
  have hA : 0 ≤ -log (1 - t) := neg_nonneg.2 (Real.log_nonpos h1t.le (by linarith))
  have hB : 0 ≤ log (L : ℝ) - log t := by
    have := Real.log_nonpos ht0.le ht1.le
    linarith
  have h1 : (1 - ∑ ω, (if X ω = Y ω then 0 else μ.w ω)) * (-log (1 - t)) ≤ -log (1 - t) := by
    have := mul_nonneg hp0 hA
    linarith
  have h2 : (∑ ω, if X ω = Y ω then 0 else μ.w ω) * (log L - log t) ≤ ε * (log L - log t) :=
    mul_le_mul_of_nonneg_right h hB
  unfold condEnt
  linarith

variable {n L : ℕ}

namespace WeakAux

/-- `H(K|Zⁿ,H) ≤ ε (log L − log t) − log (1 − t)`. -/
theorem chain (D : Discussion 2 2 n L) {ε t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (herr : D.mean Pv (fun k k' _ _ => if k = k' then 0 else 1) ≤ ε) :
    condEnt (μ D) (K D) (fun ω => (Zv D ω, Hr D ω)) ≤ ε * (log L - log t) - log (1 - t) := by
  have f1 := fano_sharp (μ D) (K D) (Kb D) ht0 ht1 (err_le D herr)
  have p1 := condIndep D
  have m1 := condEnt_mono' (μ D) (K D) (Kb D) (fun ω => (Jv D ω, Hr D ω))
  have t1 : cmi (μ D) (K D) (Jv D) (Hr D) ≤ cmi (μ D) (K D) (Zv D) (Hr D) :=
    tensorize (w₀ D) (lat D) (keyA0 D) (rec0 D)
  unfold cmi at p1 t1
  beta_reduce at p1 t1 m1 f1
  linarith

/-- The probability that Alice's key is `k`. -/
theorem law_mean (D : Discussion 2 2 n L) (k : Fin L) :
    D.mean Pv (fun k' _ _ _ => if k' = k then 1 else 0) = law (μ D) (K D) k := by
  rw [mean_eq]
  unfold law
  refine Finset.sum_congr rfl fun ω _ => ?_
  split_ifs <;> ring

/-- The probability that the record is `h` and Eve's symbols are `e`. -/
theorem law2_mean (D : Discussion 2 2 n L) (h : List (Fin D.size)) (e : Fin n → Fin 3) :
    D.mean Pv (fun _ _ h' e' => if h' = h ∧ e' = e then 1 else 0) =
      law (μ D) (fun ω => (Zv D ω, Hr D ω)) (e, h) := by
  rw [mean_eq]
  unfold law
  refine Finset.sum_congr rfl fun ω _ => ?_
  beta_reduce
  have hiff : (Zv D ω, Hr D ω) = (e, h) ↔ (Hr D ω = h ∧ Zv D ω = e) := by
    rw [Prod.mk.injEq]
    exact and_comm
  by_cases hc : Hr D ω = h ∧ Zv D ω = e
  · rw [ite_eq_left hc, ite_eq_left (hiff.2 hc)]
    ring
  · rw [ite_eq_right hc, ite_eq_right fun h' => hc (hiff.1 h')]
    ring

/-- The probability that Alice's key is `k`, the record `h` and Eve's symbols `e`. -/
theorem law3_mean (D : Discussion 2 2 n L) (k : Fin L) (h : List (Fin D.size))
    (e : Fin n → Fin 3) :
    D.mean Pv (fun k' _ h' e' => if k' = k ∧ h' = h ∧ e' = e then 1 else 0) =
      law (μ D) (fun ω => (K D ω, (Zv D ω, Hr D ω))) (k, (e, h)) := by
  rw [mean_eq]
  unfold law
  refine Finset.sum_congr rfl fun ω _ => ?_
  beta_reduce
  have hiff : (K D ω, (Zv D ω, Hr D ω)) = (k, (e, h)) ↔
      (K D ω = k ∧ Hr D ω = h ∧ Zv D ω = e) := by
    rw [Prod.mk.injEq, Prod.mk.injEq]
    exact and_congr_right fun _ => and_comm
  by_cases hc : K D ω = k ∧ Hr D ω = h ∧ Zv D ω = e
  · rw [ite_eq_left hc, ite_eq_left (hiff.2 hc)]
    ring
  · rw [ite_eq_right hc, ite_eq_right fun h' => hc (hiff.1 h')]
    ring

/-- The entropy expression of `Protocol.keyEnt` is `H(K)`. -/
theorem ent_eq (D : Discussion 2 2 n L) :
    D.mean Pv (fun k _ _ _ => -log (D.mean Pv fun k' _ _ _ => if k' = k then 1 else 0)) =
      ent (μ D) (K D) := by
  simp only [law_mean]
  rw [mean_eq, ent_eq_pointwise, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun ω _ => ?_
  ring

/-- The leakage expression of `Protocol.keyLeak` is `H(K) − H(K|Zⁿ,H)`. -/
theorem leak_eq (D : Discussion 2 2 n L) :
    D.mean Pv (fun k _ h e => log
      ((D.mean Pv fun k' _ h' e' => if k' = k ∧ h' = h ∧ e' = e then 1 else 0) /
        ((D.mean Pv fun k' _ _ _ => if k' = k then 1 else 0) *
          (D.mean Pv fun _ _ h' e' => if h' = h ∧ e' = e then 1 else 0)))) =
      ent (μ D) (K D) - condEnt (μ D) (K D) (fun ω => (Zv D ω, Hr D ω)) := by
  simp only [law_mean, law2_mean, law3_mean]
  rw [mean_eq]
  unfold condEnt
  rw [ent_eq_pointwise (μ D) (K D), ent_eq_pointwise (μ D) (fun ω => (K D ω, (Zv D ω, Hr D ω))),
    ent_eq_pointwise (μ D) (fun ω => (Zv D ω, Hr D ω))]
  have h1 := InfoAux.sum_log_div (μ D)
    (fun ω => law (μ D) (fun ω => (K D ω, (Zv D ω, Hr D ω))) (K D ω, (Zv D ω, Hr D ω)))
    (fun ω => law (μ D) (K D) (K D ω) * law (μ D) (fun ω => (Zv D ω, Hr D ω)) (Zv D ω, Hr D ω))
    (fun _ hω => law_pos (μ D) (fun ω => (K D ω, (Zv D ω, Hr D ω))) hω)
    (fun _ hω => mul_pos (law_pos (μ D) (K D) hω)
      (law_pos (μ D) (fun ω => (Zv D ω, Hr D ω)) hω))
  have h2 : ∑ ω, (μ D).w ω * log (law (μ D) (K D) (K D ω) *
      law (μ D) (fun ω => (Zv D ω, Hr D ω)) (Zv D ω, Hr D ω)) =
      ∑ ω, (μ D).w ω * log (law (μ D) (K D) (K D ω)) +
        ∑ ω, (μ D).w ω * log (law (μ D) (fun ω => (Zv D ω, Hr D ω)) (Zv D ω, Hr D ω)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rcases ((μ D).nonneg ω).eq_or_lt with h0 | hpos
    · rw [← h0]
      ring
    · rw [log_mul (law_pos (μ D) (K D) hpos).ne'
        (law_pos (μ D) (fun ω => (Zv D ω, Hr D ω)) hpos).ne']
      ring
  beta_reduce at h1 h2 ⊢
  linarith

end WeakAux

/-- Error at most `ε`, uniformity defect at most `δ` and leakage at most `δ` give
`(1 − ε) log L ≤ 2δ − ε log t − log (1 − t)` for every `0 < t < 1`. -/
theorem weak_bound (D : Discussion 2 2 n L) {ε δ t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (herr : D.mean Pv (fun k k' _ _ => if k = k' then 0 else 1) ≤ ε)
    (hH : log L - D.mean Pv (fun k _ _ _ =>
      -log (D.mean Pv fun k' _ _ _ => if k' = k then 1 else 0)) ≤ δ)
    (hI : D.mean Pv (fun k _ h e => log
      ((D.mean Pv fun k' _ h' e' => if k' = k ∧ h' = h ∧ e' = e then 1 else 0) /
        ((D.mean Pv fun k' _ _ _ => if k' = k then 1 else 0) *
          (D.mean Pv fun _ _ h' e' => if h' = h ∧ e' = e then 1 else 0)))) ≤ δ) :
    (1 - ε) * log L ≤ 2 * δ - ε * log t - log (1 - t) := by
  rw [WeakAux.ent_eq] at hH
  rw [WeakAux.leak_eq] at hI
  have hc := WeakAux.chain D ht0 ht1 herr
  linarith

end E18
