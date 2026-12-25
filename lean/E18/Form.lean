module

public import E18.FormReduce
public import E18.FormBound
public import E18.FormCont
public import E18.FormSuper
public import E18.FormExists

/-!
# Intrinsic information bounds the information of formation from below

`intrinsicInfo_le_formationCost`: `I(X;Y↓Z) ≤ log 2 · I_form(X;Y|Z)` (the intrinsic information is
in nats and the information of formation in bits), the theorem of Renner and Wolf (Theorem 5).

Take a protocol that forms `N` samples from a key uniform on `Fin K`, so that no test tells its
outputs and record from `N` samples with a record that Eve simulates, with advantage more than `ε`.
Reduce both to finite laws (`toFormDisc`, `Simulator.exists_channel`). Then

* `I(X'; Y' | C) ≤ log K` for the protocol (`FormDisc.cmi_le`);
* `I(Xᴺ; Yᴺ | C̄) ≤ I(X'; Y' | C) + ε N log |X| + 2 log 2` (`cmi_le_of_tests`);
* `N · I(X;Y↓Z) ≤ I(Xᴺ; Yᴺ | C̄)`, as `C̄` comes from a channel from Eve's samples
  (`cmi_ideal_ge`).

So `N · I(X;Y↓Z) ≤ ⌊r N⌋ log 2 + ε N log |X| + 2 log 2` for all large `N`, and letting `N` grow and
`ε` shrink gives `I(X;Y↓Z) ≤ r log 2` for every rate `r` at which `P` can be formed. As some rate
exists (`formable_card`), the bound passes to the infimum.
-/

open Filter

universe u

@[expose] public noncomputable section
namespace E18
namespace FormMainAux

theorem trunc_elim {R S : ℕ} (h : List (Fin S)) (hl : h.length = R) :
    (trunc R S h).elim [] List.ofFn = h := by
  unfold trunc
  simp only [hl, ↓reduceDIte, Option.elim]
  refine List.ext_get (by simp [hl]) fun n h1 h2 => ?_
  simp

/-- One protocol on `N` samples, from a key uniform on `Fin K`, with advantage at most `ε`. -/
theorem bound_N {x y z : ℕ} (P : Fin x → Fin y → Fin z → ℝ) (hP0 : ∀ s t e, 0 ≤ P s t e)
    (hP1 : ∑ s, ∑ t, ∑ e, P s t e = 1) (N K : ℕ) (hK : 0 < K) (D : FormProtocol.{u} x y N K)
    (E : Simulator.{u} z N D.size) {ε : ℝ}
    (h : ∀ g : (Fin N → Fin x) → (Fin N → Fin y) → List (Fin D.size) → Bool,
      |D.mean (fun s t h => if g s t h then 1 else 0) -
        E.mean P (fun s t h => if g s t h then 1 else 0)| ≤ ε) :
    (N : ℝ) * intrinsicInfo P ≤ Real.log K + ε * (N * Real.log x) + 2 * Real.log 2 := by
  obtain ⟨W, hW0, hW1, hWm⟩ := E.exists_channel D.rounds
  let D' := toFormDisc D
  let ν := idealProb P hP0 hP1 N W hW0 hW1
  have hsup := cmi_ideal_ge P hP0 hP1 N W hW0 hW1
  have hbound := D'.cmi_le hK
  have htests : ∀ g : (Fin N → Fin x) → (Fin N → Fin y) → Option (Fin D.rounds → Fin D.size) →
      Bool,
      |(∑ ω, (D'.prob hK).w ω *
          if g (D'.xA ω) (D'.yB ω) (trunc D.rounds D.size (D'.hist ω)) then 1 else 0) -
        ∑ v, ν.w v * if g v.1 v.2.1 v.2.2.2 then 1 else 0| ≤ ε := by
    intro g
    have h1 : (∑ ω, (D'.prob hK).w ω *
        if g (D'.xA ω) (D'.yB ω) (trunc D.rounds D.size (D'.hist ω)) then 1 else 0) =
        D.mean (fun s t h => if g s t (trunc D.rounds D.size h) then 1 else 0) := by
      rw [← mean_toFormDisc D, FormDisc.mean_eq _ hK]
    have h2 : (∑ v, ν.w v * if g v.1 v.2.1 v.2.2.2 then 1 else 0) =
        E.mean P (fun s t h => if g s t (trunc D.rounds D.size h) then 1 else 0) := by
      rw [hWm P g]
      simp only [ν, idealProb, Fintype.sum_prod_type, Finset.mul_sum, mul_assoc]
    rw [h1, h2]
    exact h (fun s t h => g s t (trunc D.rounds D.size h))
  have hcont := cmi_le_of_tests (D'.prob hK) ν D'.xA D'.yB
    (fun ω => trunc D.rounds D.size (D'.hist ω)) (fun v => v.1) (fun v => v.2.1)
    (fun v => v.2.2.2) htests
  have hcongr : cmi (D'.prob hK) D'.xA D'.yB (fun ω => trunc D.rounds D.size (D'.hist ω)) =
      cmi (D'.prob hK) D'.xA D'.yB D'.hist := by
    refine cmi_congr_right _ _ _ _ _ (fun o => o.elim [] List.ofFn) (trunc D.rounds D.size)
      (fun ω => ?_) (fun ω => rfl)
    exact (trunc_elim _ (FormAux.disc_record_length _ _ _ _ _)).symm
  have hcard : Real.log (Fintype.card (Fin N → Fin x)) = N * Real.log x := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow, Real.log_pow]
  rw [hcard, hcongr] at hcont
  linarith

end FormMainAux

open FormMainAux

/-- `I(X;Y↓Z) ≤ log 2 · I_form(X;Y|Z)`: the intrinsic information (in nats) is a lower bound on
the information of formation (in bits), the theorem of Renner and Wolf. -/
theorem intrinsicInfo_le_formationCost {x y z : ℕ} (P : Fin x → Fin y → Fin z → ℝ)
    (hP0 : ∀ s t e, 0 ≤ P s t e) (hP1 : ∑ s, ∑ t, ∑ e, P s t e = 1) :
    intrinsicInfo P ≤ Real.log 2 * formationCost.{u} P := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hx : 1 ≤ x := by
    rcases Nat.eq_zero_or_pos x with rfl | hx
    · simp at hP1
    · exact hx
  have hlogx : 0 ≤ Real.log x := Real.log_nonneg (by exact_mod_cast hx)
  have hne : (y : ℝ) ∈ {r : ℝ | 0 ≤ r ∧ formable.{u} P r} :=
    ⟨Nat.cast_nonneg y, formable_card P hP0 hP1⟩
  have key : ∀ r ∈ {r : ℝ | 0 ≤ r ∧ formable.{u} P r}, intrinsicInfo P / Real.log 2 ≤ r := by
    rintro r ⟨hr0, hr⟩
    rw [div_le_iff₀ hlog2]
    by_contra hlt
    rw [not_le] at hlt
    set d := intrinsicInfo P - r * Real.log 2 with hd
    have hd0 : 0 < d := by linarith
    set ε := d / (2 * (Real.log x + 1)) with hε
    have hε0 : 0 < ε := div_pos hd0 (by linarith)
    have hεx : ε * Real.log x ≤ d / 2 := by
      rw [hε, div_mul_eq_mul_div, div_le_div_iff₀ (by linarith) (by norm_num)]
      nlinarith
    obtain ⟨N, hN, hNbig⟩ := ((hr ε hε0).and
      (eventually_gt_atTop ⌈8 * Real.log 2 / d⌉₊)).exists
    obtain ⟨D, E, hDE⟩ := hN
    have hK : 0 < 2 ^ ⌊r * N⌋₊ := pow_pos two_pos _
    have hb := bound_N P hP0 hP1 N _ hK D E hDE
    have hlogK : Real.log ((2 ^ ⌊r * N⌋₊ : ℕ) : ℝ) ≤ r * N * Real.log 2 := by
      rw [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat]
      exact mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) hlog2.le
    have hNd : 8 * Real.log 2 / d < N :=
      lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast hNbig)
    have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have h8 : 8 * Real.log 2 < N * d := by
      rwa [div_lt_iff₀ hd0] at hNd
    have hεN : ε * (N * Real.log x) ≤ N * (d / 2) := by nlinarith
    have : (N : ℝ) * intrinsicInfo P = N * (r * Real.log 2) + N * d := by rw [hd]; ring
    nlinarith
  have hle := le_csInf ⟨_, hne⟩ key
  rw [div_le_iff₀ hlog2] at hle
  unfold formationCost
  linarith

end E18
