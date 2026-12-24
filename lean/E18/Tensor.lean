module

public import E18.Single

/-!
# Less noisy for n independent uses, given a variable of the source

`prodNoise w₀ ℓ` adds to a finite probability space `Ω₀` the outputs of `n` independent uses of the
two channels: coordinate `r` sends the latent bit `ℓ r` through `WZ` and through `WJ`. For variables
`A` and `B` of `Ω₀`, `I(A; Jⁿ | B) ≤ I(A; Zⁿ | B)`.

Proof (hybrid argument). Let `T_i` show `Z_r` for `r < i` and `J_r` for `r ≥ i`, so `T_0 ≅ Jⁿ` and
`T_n ≅ Zⁿ`. Let `V_i` be `T_i` with coordinate `i` hidden, so `T_i ≅ (J_i, V_i)` and
`T_{i+1} ≅ (Z_i, V_i)`. By `cmi_pair`, `I(A; T_{i+1} | B) − I(A; T_i | B) =
I(A; Z_i | V_i, B) − I(A; J_i | V_i, B) ≥ 0` by `lessNoisy` with `C = (V_i, B)` and `L = ℓ i`: the
pair `(Z_i, J_i)` is produced from `ℓ i` independently of everything else, which is `hfac`.
-/

open Real Finset

@[expose] public noncomputable section
namespace E18

variable {Ω₀ : Type*} [Fintype Ω₀]

namespace TensorAux

/-- A pair of strings is a string of pairs. -/
theorem sum_pair {n : ℕ} (F : (Fin n → Fin 3) × (Fin n → Fin 2) → ℝ) :
    ∑ p, F p = ∑ u : Fin n → Fin 3 × Fin 2, F (fun r => (u r).1, fun r => (u r).2) := by
  refine (Fintype.sum_equiv
    (Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => Fin 3) (fun _ => Fin 2)) _ _ ?_).symm
  intro u
  rfl

theorem sum_WZ_WJ (l : Fin 2) : ∑ x : Fin 3 × Fin 2, WZ l x.1 * WJ l x.2 = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [← Finset.mul_sum, WJ_sum, mul_one, WZ_sum]

theorem sum_prod_W {n : ℕ} (l : Fin n → Fin 2) :
    ∑ p : (Fin n → Fin 3) × (Fin n → Fin 2), ∏ r, (WZ (l r) (p.1 r) * WJ (l r) (p.2 r)) = 1 :=
  calc ∑ p : (Fin n → Fin 3) × (Fin n → Fin 2), ∏ r, (WZ (l r) (p.1 r) * WJ (l r) (p.2 r))
      = ∑ u : Fin n → Fin 3 × Fin 2, ∏ r, (WZ (l r) (u r).1 * WJ (l r) (u r).2) := sum_pair _
    _ = ∏ r, ∑ x : Fin 3 × Fin 2, WZ (l r) x.1 * WJ (l r) x.2 :=
      (Fintype.prod_sum fun r (x : Fin 3 × Fin 2) => WZ (l r) x.1 * WJ (l r) x.2).symm
    _ = 1 := Finset.prod_eq_one fun r _ => sum_WZ_WJ (l r)

theorem sum_w {n : ℕ} (l : Fin n → Fin 2) (c : ℝ) :
    ∑ y : (Fin n → Fin 3) × (Fin n → Fin 2), c * ∏ r, (WZ (l r) (y.1 r) * WJ (l r) (y.2 r)) =
      c := by
  rw [← Finset.mul_sum, sum_prod_W, mul_one]

end TensorAux

/-- `Ω₀` together with `n` independent uses of both channels on the latent bits `ℓ r`. -/
def prodNoise (w₀ : FinProb Ω₀) {n : ℕ} (ℓ : Fin n → Ω₀ → Fin 2) :
    FinProb (Ω₀ × ((Fin n → Fin 3) × (Fin n → Fin 2))) where
  w ω := w₀.w ω.1 * ∏ r, (WZ (ℓ r ω.1) (ω.2.1 r) * WJ (ℓ r ω.1) (ω.2.2 r))
  nonneg := by
    intro ω
    exact mul_nonneg (w₀.nonneg _)
      (Finset.prod_nonneg fun r _ => mul_nonneg (WZ_nonneg _ _) (WJ_nonneg _ _))
  sum_one := by
    rw [Fintype.sum_prod_type]
    exact (Finset.sum_congr rfl fun ω₀ _ =>
      TensorAux.sum_w (fun r => ℓ r ω₀) (w₀.w ω₀)).trans w₀.sum_one

namespace TensorAux

theorem prodNoise_w (w₀ : FinProb Ω₀) {n : ℕ} (ℓ : Fin n → Ω₀ → Fin 2)
    (ω : Ω₀ × ((Fin n → Fin 3) × (Fin n → Fin 2))) :
    (prodNoise w₀ ℓ).w ω =
      w₀.w ω.1 * ∏ r, (WZ (ℓ r ω.1) (ω.2.1 r) * WJ (ℓ r ω.1) (ω.2.2 r)) :=
  rfl

/-- Fixing coordinate `k` of a product weight, when the rest of the summand ignores it. -/
theorem sum_ite_coord {X : Type*} [Fintype X] [DecidableEq X] {n : ℕ} (k : Fin n)
    (p : Fin n → X → ℝ) (hp : ∑ x, p k x = 1) (h : (Fin n → X) → ℝ)
    (hh : ∀ u x, h (Function.update u k x) = h u) (x : X) :
    ∑ u, (if u k = x then h u * ∏ r, p r (u r) else 0) = p k x * ∑ u, h u * ∏ r, p r (u r) := by
  have hprod : ∀ u : Fin n → X, ∏ r, p r (u r) = p k (u k) * ∏ r ∈ univ.erase k, p r (u r) :=
    fun u => (Finset.mul_prod_erase univ (fun r => p r (u r)) (mem_univ k)).symm
  have hH : ∀ u y, h (Function.update u k y) *
      ∏ r ∈ univ.erase k, p r (Function.update u k y r) =
      h u * ∏ r ∈ univ.erase k, p r (u r) := by
    intro u y
    rw [hh]
    congr 1
    exact Finset.prod_congr rfl fun r hr => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hr)]
  have hfib : ∀ y, (∑ u, if u k = y then h u * ∏ r ∈ univ.erase k, p r (u r) else 0) =
      ∑ u, if u k = x then h u * ∏ r ∈ univ.erase k, p r (u r) else 0 := by
    intro y
    rw [← Finset.sum_filter, ← Finset.sum_filter]
    refine Finset.sum_nbij' (fun u => Function.update u k x) (fun u => Function.update u k y)
      ?_ ?_ ?_ ?_ ?_
    · intro u _
      simp
    · intro u _
      simp
    · intro u hu
      rw [Finset.mem_filter] at hu
      refine (Function.update_idem _ _ _).trans ?_
      rw [← hu.2, Function.update_eq_self]
    · intro u hu
      rw [Finset.mem_filter] at hu
      refine (Function.update_idem _ _ _).trans ?_
      rw [← hu.2, Function.update_eq_self]
    · intro u _
      exact (hH u x).symm
  have hS : ∑ u, h u * ∏ r, p r (u r) =
      ∑ u, if u k = x then h u * ∏ r ∈ univ.erase k, p r (u r) else 0 := by
    calc ∑ u, h u * ∏ r, p r (u r)
        = ∑ u, ∑ y, if u k = y then p k y * (h u * ∏ r ∈ univ.erase k, p r (u r)) else 0 := by
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.sum_ite_eq, ite_eq_left (mem_univ _), hprod]
          ring
      _ = ∑ y, ∑ u, if u k = y then p k y * (h u * ∏ r ∈ univ.erase k, p r (u r)) else 0 :=
          Finset.sum_comm
      _ = ∑ y, p k y * ∑ u, if u k = y then h u * ∏ r ∈ univ.erase k, p r (u r) else 0 := by
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ => ?_
          split_ifs <;> ring
      _ = ∑ y, p k y * ∑ u, if u k = x then h u * ∏ r ∈ univ.erase k, p r (u r) else 0 := by
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [hfib y]
      _ = ∑ u, if u k = x then h u * ∏ r ∈ univ.erase k, p r (u r) else 0 := by
          rw [← Finset.sum_mul, hp, one_mul]
  rw [hS, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  split_ifs with hu
  · rw [hprod, hu]
    ring
  · rw [mul_zero]

/-- Fixing both outputs of coordinate `k`, when the rest of the summand ignores them. -/
theorem sum_ite_noise (w₀ : FinProb Ω₀) {n : ℕ} (ℓ : Fin n → Ω₀ → Fin 2) (k : Fin n)
    (g : Ω₀ × ((Fin n → Fin 3) × (Fin n → Fin 2)) → ℝ)
    (hg : ∀ ω₀ zs js z j,
      g (ω₀, (Function.update zs k z, Function.update js k j)) = g (ω₀, (zs, js)))
    (z : Fin 3) (j : Fin 2) :
    ∑ ω, (if ω.2.1 k = z ∧ ω.2.2 k = j then g ω * (prodNoise w₀ ℓ).w ω else 0) =
      ∑ ω, g ω * (prodNoise w₀ ℓ).w ω * (WZ (ℓ k ω.1) z * WJ (ℓ k ω.1) j) := by
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun ω₀ _ => ?_
  rw [sum_pair, sum_pair]
  have hh : ∀ (u : Fin n → Fin 3 × Fin 2) (x : Fin 3 × Fin 2),
      g (ω₀, (fun r => (Function.update u k x r).1, fun r => (Function.update u k x r).2)) *
        w₀.w ω₀ = g (ω₀, (fun r => (u r).1, fun r => (u r).2)) * w₀.w ω₀ := by
    intro u x
    have e1 : (fun r => (Function.update u k x r).1) =
        Function.update (fun r => (u r).1) k x.1 := by
      funext r
      rcases eq_or_ne r k with rfl | hr
      · simp
      · simp only [Function.update_of_ne hr]
    have e2 : (fun r => (Function.update u k x r).2) =
        Function.update (fun r => (u r).2) k x.2 := by
      funext r
      rcases eq_or_ne r k with rfl | hr
      · simp
      · simp only [Function.update_of_ne hr]
    rw [e1, e2, hg]
  refine (Finset.sum_congr rfl fun u _ => ?_).trans <| (sum_ite_coord k
    (fun r (x : Fin 3 × Fin 2) => WZ (ℓ r ω₀) x.1 * WJ (ℓ r ω₀) x.2) (sum_WZ_WJ _)
    (fun u => g (ω₀, (fun r => (u r).1, fun r => (u r).2)) * w₀.w ω₀) hh (z, j)).trans <|
    (Finset.mul_sum _ _ _).trans <| Finset.sum_congr rfl fun u _ => ?_
  · simp only [prodNoise_w, Prod.ext_iff]
    split_ifs <;> ring
  · simp only [prodNoise_w]
    ring

/-- The pair `(Z_k, J_k)` is produced from `ℓ k` independently of a variable `C` that ignores
coordinate `k`: the hypothesis `hfac` of `lessNoisy`. -/
theorem hfac_of_inv (w₀ : FinProb Ω₀) {n : ℕ} (ℓ : Fin n → Ω₀ → Fin 2) (k : Fin n)
    {α γ : Type*} [DecidableEq α] [DecidableEq γ] (A : Ω₀ → α)
    (C : Ω₀ × ((Fin n → Fin 3) × (Fin n → Fin 2)) → γ)
    (hC : ∀ ω₀ zs js z j,
      C (ω₀, (Function.update zs k z, Function.update js k j)) = C (ω₀, (zs, js)))
    (a : α) (c : γ) (l : Fin 2) (z : Fin 3) (j : Fin 2) :
    law (prodNoise w₀ ℓ) (fun ω => (A ω.1, C ω, ℓ k ω.1, ω.2.1 k, ω.2.2 k)) (a, c, l, z, j) =
      law (prodNoise w₀ ℓ) (fun ω => (A ω.1, C ω, ℓ k ω.1)) (a, c, l) * WZ l z * WJ l j := by
  simp only [law]
  rw [mul_assoc, Finset.sum_mul]
  refine (Finset.sum_congr rfl fun ω _ => ?_).trans <|
    (sum_ite_noise w₀ ℓ k (fun ω => if (A ω.1, C ω, ℓ k ω.1) = (a, c, l) then 1 else 0)
      (fun _ _ _ _ _ => by simp only [hC]) z j).trans <|
    Finset.sum_congr rfl fun ω _ => ?_
  · simp only [Prod.mk.injEq]
    split_ifs <;> first | ring1 | (exfalso; tauto)
  · simp only [Prod.mk.injEq]
    split_ifs with h
    · rw [h.2.2]
      ring
    · ring

/-- One step of the hybrid argument, for a representation `T ≅ (J_k, V)`, `T' ≅ (Z_k, V)` with
`V` ignoring coordinate `k`. -/
theorem step_gen (w₀ : FinProb Ω₀) {n : ℕ} (ℓ : Fin n → Ω₀ → Fin 2) {α β τ ν : Type*}
    [DecidableEq α] [DecidableEq β] [DecidableEq τ] [DecidableEq ν] (A : Ω₀ → α) (B : Ω₀ → β)
    (k : Fin n) (T T' : (Fin n → Fin 3) × (Fin n → Fin 2) → τ)
    (V : (Fin n → Fin 3) × (Fin n → Fin 2) → ν)
    (f : τ → Fin 2 × ν) (g : Fin 2 × ν → τ)
    (hf : ∀ p, (p.2 k, V p) = f (T p)) (hg : ∀ p, T p = g (p.2 k, V p))
    (f' : τ → Fin 3 × ν) (g' : Fin 3 × ν → τ)
    (hf' : ∀ p, (p.1 k, V p) = f' (T' p)) (hg' : ∀ p, T' p = g' (p.1 k, V p))
    (hV : ∀ zs js z j, V (Function.update zs k z, Function.update js k j) = V (zs, js)) :
    cmi (prodNoise w₀ ℓ) (fun ω => A ω.1) (fun ω => T ω.2) (fun ω => B ω.1) ≤
      cmi (prodNoise w₀ ℓ) (fun ω => A ω.1) (fun ω => T' ω.2) (fun ω => B ω.1) := by
  rw [cmi_congr_mid (prodNoise w₀ ℓ) (fun ω => A ω.1) (fun ω => T ω.2)
      (fun ω => (ω.2.2 k, V ω.2)) (fun ω => B ω.1) f g (fun ω => hf ω.2) (fun ω => hg ω.2),
    cmi_congr_mid (prodNoise w₀ ℓ) (fun ω => A ω.1) (fun ω => T' ω.2)
      (fun ω => (ω.2.1 k, V ω.2)) (fun ω => B ω.1) f' g' (fun ω => hf' ω.2)
      (fun ω => hg' ω.2), cmi_pair, cmi_pair]
  have := lessNoisy (prodNoise w₀ ℓ) (fun ω => A ω.1) (fun ω => (V ω.2, B ω.1))
    (fun ω => ℓ k ω.1) (fun ω => ω.2.1 k) (fun ω => ω.2.2 k)
    (hfac_of_inv w₀ ℓ k A (fun ω => (V ω.2, B ω.1)) (fun _ _ _ _ _ => by simp only [hV]))
  linarith

/-- One step of the hybrid argument: showing `Z_k` instead of `J_k`. -/
theorem step (w₀ : FinProb Ω₀) {n : ℕ} (ℓ : Fin n → Ω₀ → Fin 2) {α β : Type*}
    [DecidableEq α] [DecidableEq β] (A : Ω₀ → α) (B : Ω₀ → β) (k : Fin n) :
    cmi (prodNoise w₀ ℓ) (fun ω => A ω.1)
        (fun ω => (fun r : Fin n => if (r : ℕ) < (k : ℕ) then ω.2.1 r else 0,
          fun r : Fin n => if (r : ℕ) < (k : ℕ) then 0 else ω.2.2 r)) (fun ω => B ω.1) ≤
      cmi (prodNoise w₀ ℓ) (fun ω => A ω.1)
        (fun ω => (fun r : Fin n => if (r : ℕ) < (k : ℕ) + 1 then ω.2.1 r else 0,
          fun r : Fin n => if (r : ℕ) < (k : ℕ) + 1 then 0 else ω.2.2 r)) (fun ω => B ω.1) := by
  refine step_gen w₀ ℓ A B k
    (fun p => (fun r : Fin n => if (r : ℕ) < (k : ℕ) then p.1 r else 0,
      fun r : Fin n => if (r : ℕ) < (k : ℕ) then 0 else p.2 r))
    (fun p => (fun r : Fin n => if (r : ℕ) < (k : ℕ) + 1 then p.1 r else 0,
      fun r : Fin n => if (r : ℕ) < (k : ℕ) + 1 then 0 else p.2 r))
    (fun p => (fun r : Fin n => if (r : ℕ) < (k : ℕ) then p.1 r else 0,
      fun r : Fin n => if (r : ℕ) ≤ (k : ℕ) then 0 else p.2 r))
    (fun t : (Fin n → Fin 3) × (Fin n → Fin 2) => (t.2 k, (t.1, Function.update t.2 k 0)))
    (fun q : Fin 2 × ((Fin n → Fin 3) × (Fin n → Fin 2)) =>
      (q.2.1, Function.update q.2.2 k q.1)) ?_ ?_
    (fun t : (Fin n → Fin 3) × (Fin n → Fin 2) => (t.1 k, (Function.update t.1 k 0, t.2)))
    (fun q : Fin 3 × ((Fin n → Fin 3) × (Fin n → Fin 2)) =>
      (Function.update q.2.1 k q.1, q.2.2)) ?_ ?_ ?_
  · intro p
    refine Prod.ext ?_ (Prod.ext rfl (funext fun r => ?_))
    · simp
    · rcases eq_or_ne r k with rfl | hr
      · simp
      · have hr' := Fin.val_ne_of_ne hr
        simp only [Function.update_of_ne hr]
        split_ifs <;> first | rfl | (exfalso; omega)
  · intro p
    refine Prod.ext rfl (funext fun r => ?_)
    rcases eq_or_ne r k with rfl | hr
    · simp
    · have hr' := Fin.val_ne_of_ne hr
      simp only [Function.update_of_ne hr]
      split_ifs <;> first | rfl | (exfalso; omega)
  · intro p
    refine Prod.ext ?_ (Prod.ext (funext fun r => ?_) (funext fun r => ?_))
    · simp
    · rcases eq_or_ne r k with rfl | hr
      · simp
      · have hr' := Fin.val_ne_of_ne hr
        simp only [Function.update_of_ne hr]
        split_ifs <;> first | rfl | (exfalso; omega)
    · dsimp only
      split_ifs <;> first | rfl | (exfalso; omega)
  · intro p
    refine Prod.ext (funext fun r => ?_) (funext fun r => ?_)
    · rcases eq_or_ne r k with rfl | hr
      · simp
      · have hr' := Fin.val_ne_of_ne hr
        simp only [Function.update_of_ne hr]
        split_ifs <;> first | rfl | (exfalso; omega)
    · dsimp only
      split_ifs <;> first | rfl | (exfalso; omega)
  · intro zs js z j
    refine Prod.ext (funext fun r => ?_) (funext fun r => ?_)
    · rcases eq_or_ne r k with rfl | hr
      · simp
      · simp only [Function.update_of_ne hr]
    · rcases eq_or_ne r k with rfl | hr
      · simp
      · simp only [Function.update_of_ne hr]

/-- The hybrids increase. -/
theorem mono (w₀ : FinProb Ω₀) {n : ℕ} (ℓ : Fin n → Ω₀ → Fin 2) {α β : Type*}
    [DecidableEq α] [DecidableEq β] (A : Ω₀ → α) (B : Ω₀ → β) (i : ℕ) (hi : i ≤ n) :
    cmi (prodNoise w₀ ℓ) (fun ω => A ω.1)
        (fun ω => (fun r : Fin n => if (r : ℕ) < 0 then ω.2.1 r else 0,
          fun r : Fin n => if (r : ℕ) < 0 then 0 else ω.2.2 r)) (fun ω => B ω.1) ≤
      cmi (prodNoise w₀ ℓ) (fun ω => A ω.1)
        (fun ω => (fun r : Fin n => if (r : ℕ) < i then ω.2.1 r else 0,
          fun r : Fin n => if (r : ℕ) < i then 0 else ω.2.2 r)) (fun ω => B ω.1) := by
  induction i with
  | zero => exact le_rfl
  | succ i ih => exact (ih (by omega)).trans (step w₀ ℓ A B ⟨i, by omega⟩)

/-- The first hybrid shows `Jⁿ`. -/
theorem cmi_J (w₀ : FinProb Ω₀) {n : ℕ} (ℓ : Fin n → Ω₀ → Fin 2) {α β : Type*}
    [DecidableEq α] [DecidableEq β] (A : Ω₀ → α) (B : Ω₀ → β) :
    cmi (prodNoise w₀ ℓ) (fun ω => A ω.1) (fun ω => ω.2.2) (fun ω => B ω.1) =
      cmi (prodNoise w₀ ℓ) (fun ω => A ω.1)
        (fun ω => (fun r : Fin n => if (r : ℕ) < 0 then ω.2.1 r else 0,
          fun r : Fin n => if (r : ℕ) < 0 then 0 else ω.2.2 r)) (fun ω => B ω.1) :=
  cmi_congr_mid _ _ _ _ _ (fun js : Fin n → Fin 2 => ((fun _ => 0 : Fin n → Fin 3), js))
    (fun t : (Fin n → Fin 3) × (Fin n → Fin 2) => t.2) (fun _ => by simp) (fun _ => by simp)

/-- The last hybrid shows `Zⁿ`. -/
theorem cmi_Z (w₀ : FinProb Ω₀) {n : ℕ} (ℓ : Fin n → Ω₀ → Fin 2) {α β : Type*}
    [DecidableEq α] [DecidableEq β] (A : Ω₀ → α) (B : Ω₀ → β) :
    cmi (prodNoise w₀ ℓ) (fun ω => A ω.1)
        (fun ω => (fun r : Fin n => if (r : ℕ) < n then ω.2.1 r else 0,
          fun r : Fin n => if (r : ℕ) < n then 0 else ω.2.2 r)) (fun ω => B ω.1) =
      cmi (prodNoise w₀ ℓ) (fun ω => A ω.1) (fun ω => ω.2.1) (fun ω => B ω.1) :=
  cmi_congr_mid _ _ _ _ _ (fun t : (Fin n → Fin 3) × (Fin n → Fin 2) => t.1)
    (fun zs : Fin n → Fin 3 => (zs, (fun _ => 0 : Fin n → Fin 2))) (fun _ => by simp)
    (fun _ => by simp)

end TensorAux

theorem tensorize (w₀ : FinProb Ω₀) {n : ℕ} (ℓ : Fin n → Ω₀ → Fin 2)
    {α β : Type*} [DecidableEq α] [DecidableEq β] (A : Ω₀ → α) (B : Ω₀ → β) :
    cmi (prodNoise w₀ ℓ) (fun ω => A ω.1) (fun ω => ω.2.2) (fun ω => B ω.1) ≤
      cmi (prodNoise w₀ ℓ) (fun ω => A ω.1) (fun ω => ω.2.1) (fun ω => B ω.1) := by
  rw [TensorAux.cmi_J w₀ ℓ A B]
  exact (TensorAux.mono w₀ ℓ A B n le_rfl).trans (TensorAux.cmi_Z w₀ ℓ A B).le

end E18
