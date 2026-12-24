module

public import E18.Model
public import E18.Cont

/-!
# From `Discussion.mean` to the probability space

`mean_eq`: summing the weights of `μ D` over the latent bits and over `Jⁿ` gives the weights
`∏_r Pv (s r) (t r) (e r) / (coinsA · coinsB)` of `Discussion.mean` (`Pv_eq`, `WJ_sum`). So the
error condition of `secretRate` bounds the probability that the keys differ (`err_le`), and its
secrecy condition, applied to the test "the joint weight exceeds the uniform one", bounds `tvU`
(`tv_le`).
-/

open Finset

@[expose] public noncomputable section
namespace E18

variable {n L : ℕ}

namespace BridgeAux

/-- The weight of a point of the whole space. -/
theorem μ_w (D : Discussion 2 2 n L) (ω : Space D) :
    (μ D).w ω = (∏ r, Qv (ω.1.1 r) (ω.1.2.1 r) (ω.1.2.2.1 r)) / (D.coinsA * D.coinsB) *
      ∏ r, (WZ (ω.1.2.2.1 r) (ω.2.1 r) * WJ (ω.1.2.2.1 r) (ω.2.2 r)) := rfl

/-- Summing out the latent bits and the auxiliary symbols gives `Pv` on each coordinate. -/
theorem marg (s t : Fin n → Fin 2) (e : Fin n → Fin 3) :
    ∑ l : Fin n → Fin 2, ∑ js : Fin n → Fin 2,
      (∏ r, Qv (s r) (t r) (l r)) * ∏ r, (WZ (l r) (e r) * WJ (l r) (js r)) =
    ∏ r, Pv (s r) (t r) (e r) := by
  have hJ : ∀ l : Fin n → Fin 2,
      ∑ js : Fin n → Fin 2, ∏ r, (WZ (l r) (e r) * WJ (l r) (js r)) = ∏ r, WZ (l r) (e r) := by
    intro l
    rw [← Fintype.prod_sum fun r (j : Fin 2) => WZ (l r) (e r) * WJ (l r) j]
    refine Finset.prod_congr rfl fun r _ => ?_
    rw [← Finset.mul_sum, WJ_sum, mul_one]
  calc ∑ l : Fin n → Fin 2, ∑ js : Fin n → Fin 2,
        (∏ r, Qv (s r) (t r) (l r)) * ∏ r, (WZ (l r) (e r) * WJ (l r) (js r))
      = ∑ l : Fin n → Fin 2, ∏ r, (Qv (s r) (t r) (l r) * WZ (l r) (e r)) := by
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [← Finset.mul_sum, hJ l, Finset.prod_mul_distrib]
    _ = ∏ r, ∑ a, Qv (s r) (t r) a * WZ a (e r) :=
        (Fintype.prod_sum fun r a => Qv (s r) (t r) a * WZ a (e r)).symm
    _ = ∏ r, Pv (s r) (t r) (e r) := Finset.prod_congr rfl fun _ _ => (Pv_eq _ _ _).symm

/-- The coordinates of the whole space, in the order of `Discussion.mean`. -/
def reorder (D : Discussion 2 2 n L) : Space D ≃
    (Fin n → Fin 2) × (Fin n → Fin 2) × (Fin n → Fin 3) × Fin D.coinsA × Fin D.coinsB ×
      (Fin n → Fin 2) × (Fin n → Fin 2) where
  toFun ω := (ω.1.1, ω.1.2.1, ω.2.1, ω.1.2.2.2.1, ω.1.2.2.2.2, ω.1.2.2.1, ω.2.2)
  invFun x := ((x.1, x.2.1, x.2.2.2.2.2.1, x.2.2.2.1, x.2.2.2.2.1), (x.2.2.1, x.2.2.2.2.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

/-- A sum over the whole space, in the order of `Discussion.mean`. -/
theorem sum_space (D : Discussion 2 2 n L) (H : Space D → ℝ) :
    ∑ ω, H ω = ∑ s : Fin n → Fin 2, ∑ t : Fin n → Fin 2, ∑ e : Fin n → Fin 3,
      ∑ i : Fin D.coinsA, ∑ j : Fin D.coinsB, ∑ l : Fin n → Fin 2, ∑ js : Fin n → Fin 2,
        H ((s, t, l, i, j), (e, js)) := by
  rw [← (reorder D).symm.sum_comp H]
  simp only [Fintype.sum_prod_type]
  rfl

/-- `tvU` is the gain of the test "the joint weight exceeds the uniform one". -/
theorem tvU_eq {Ω : Type*} [Fintype Ω] {β : Type*} [DecidableEq β] (ν : FinProb Ω) {m : ℕ}
    (A : Ω → Fin m) (E : Ω → β) (g : Fin m → β → Bool)
    (hg : ∀ k b, g k b = true ↔ law ν (fun ω => (A ω, E ω)) (k, b) > law ν E b / m) :
    tvU ν A E = ∑ ω, ν.w ω * (if g (A ω) (E ω) then 1 else 0) -
      ∑ ω, ν.w ω * ((∑ k, if g k (E ω) then 1 else 0) / m) := by
  have hmax : ∀ k b, max (law ν (fun ω => (A ω, E ω)) (k, b) - law ν E b / m) 0 =
      (if g k b then 1 else 0) * law ν (fun ω => (A ω, E ω)) (k, b) -
        (if g k b then 1 else 0) * (law ν E b / m) := by
    intro k b
    split_ifs with h
    · rw [max_eq_left (sub_nonneg.2 (le_of_lt ((hg k b).1 h)))]
      ring
    · rw [max_eq_right (sub_nonpos.2 (not_lt.1 fun hp => h ((hg k b).2 hp)))]
      ring
  have h1 : ∑ ω, ν.w ω * (if g (A ω) (E ω) then 1 else 0) =
      ∑ b ∈ univ.image E, ∑ k,
        (if g k b then 1 else 0) * law ν (fun ω => (A ω, E ω)) (k, b) := by
    calc ∑ ω, ν.w ω * (if g (A ω) (E ω) then 1 else 0)
        = ∑ a ∈ univ.image (fun ω => (A ω, E ω)),
            law ν (fun ω => (A ω, E ω)) a * (if g a.1 a.2 then 1 else 0) :=
          sum_comp ν (fun ω => (A ω, E ω)) (fun a => if g a.1 a.2 then 1 else 0)
      _ = ∑ a ∈ (univ : Finset (Fin m)) ×ˢ univ.image E,
            law ν (fun ω => (A ω, E ω)) a * (if g a.1 a.2 then 1 else 0) := by
          apply Finset.sum_subset
          · intro a ha
            obtain ⟨ω, -, rfl⟩ := Finset.mem_image.1 ha
            exact Finset.mem_product.2
              ⟨Finset.mem_univ _, Finset.mem_image_of_mem E (Finset.mem_univ ω)⟩
          · intro a _ ha
            rw [law_eq_zero ν _ ha, zero_mul]
      _ = ∑ b ∈ univ.image E, ∑ k,
            law ν (fun ω => (A ω, E ω)) (k, b) * (if g k b then 1 else 0) :=
          Finset.sum_product_right _ _ _
      _ = ∑ b ∈ univ.image E, ∑ k,
            (if g k b then 1 else 0) * law ν (fun ω => (A ω, E ω)) (k, b) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have h2 : ∑ ω, ν.w ω * ((∑ k, if g k (E ω) then 1 else 0) / m) =
      ∑ b ∈ univ.image E, ∑ k, (if g k b then 1 else 0) * (law ν E b / m) := by
    rw [sum_comp ν E (fun b => (∑ k, if g k b then 1 else 0) / m)]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.sum_mul]
    ring
  rw [h1, h2, ← Finset.sum_sub_distrib]
  unfold tvU
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ => hmax k b

end BridgeAux

theorem mean_eq (D : Discussion 2 2 n L)
    (g : Fin L → Fin L → List (Fin D.size) → (Fin n → Fin 3) → ℝ) :
    D.mean Pv g = ∑ ω, (μ D).w ω * g (K D ω) (Kb D ω) (Hr D ω) (Zv D ω) := by
  rw [BridgeAux.sum_space D]
  unfold Discussion.mean
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ =>
    Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => ?_
  simp only [K, Kb, Hr, Zv, keyA0, keyB0, rec0, BridgeAux.μ_w]
  rw [← BridgeAux.marg s t e]
  simp only [Finset.sum_div, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun js _ => ?_
  ring

theorem err_le (D : Discussion 2 2 n L) {ε : ℝ}
    (herr : D.mean Pv (fun k k' _ _ => if k = k' then 0 else 1) ≤ ε) :
    (∑ ω, if K D ω = Kb D ω then 0 else (μ D).w ω) ≤ ε := by
  rw [mean_eq] at herr
  refine le_trans (le_of_eq ?_) herr
  refine Finset.sum_congr rfl fun ω _ => ?_
  split_ifs <;> ring

theorem tv_le (D : Discussion 2 2 n L) {ε : ℝ}
    (hsec : ∀ g : Fin L → List (Fin D.size) → (Fin n → Fin 3) → Bool,
      |D.mean Pv (fun k _ h e => if g k h e then 1 else 0) -
        D.mean Pv (fun _ _ h e => (∑ k, if g k h e then 1 else 0) / (L : ℝ))| ≤ ε) :
    tvU (μ D) (K D) (fun ω => (Zv D ω, Hr D ω)) ≤ ε := by
  have h := hsec fun k r e =>
    decide (law (μ D) (fun ω => (K D ω, (Zv D ω, Hr D ω))) (k, (e, r)) >
      law (μ D) (fun ω => (Zv D ω, Hr D ω)) (e, r) / L)
  rw [mean_eq, mean_eq] at h
  exact (BridgeAux.tvU_eq (μ D) (K D) (fun ω => (Zv D ω, Hr D ω))
    (fun k b => decide (law (μ D) (fun ω => (K D ω, (Zv D ω, Hr D ω))) (k, b) >
      law (μ D) (fun ω => (Zv D ω, Hr D ω)) b / L))
    (fun _ _ => ⟨of_decide_eq_true, decide_eq_true⟩)).trans_le ((le_abs_self _).trans h)

end E18
