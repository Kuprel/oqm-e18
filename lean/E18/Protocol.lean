module

public import E18.Model

/-!
# Given the auxiliary symbols and the record, the two keys are independent

Summing out the latent bits and Eve's symbols, the weight of `(s, t, Jⁿ = j, coins)` is
`∏_r αJ (j r) (s r) · βJ (j r) (t r) / (coinsA · coinsB)` (`decouple`): a product of a function of
Alice's data `(s, i)` and a function of Bob's data `(t, i')`. Public discussion keeps this product
form: the record equals `h` exactly when Alice's messages in `h` are those she would send on
`(s, i)` and Bob's are those he would send on `(t, i')` (a rectangle, by induction on the rounds).
Alice's key is a function of `(s, i, h)` and Bob's of `(t, i', h)`. So the law of `(K, Kb, Jⁿ, H)`
factorizes as in `cmi_eq_zero_of_factor`.
-/

open Finset

@[expose] public noncomputable section
namespace E18

variable {n L : ℕ}

namespace ProtocolAux

section Marg

variable {Ω : Type*} [Fintype Ω] {α β γ : Type*} [DecidableEq α] [DecidableEq β]
  [DecidableEq γ]

/-- Summing out the first component of a law. -/
theorem sum_law_fst [Fintype α] (μ : FinProb Ω) (X : Ω → α) (Z : Ω → γ) (c : γ) :
    ∑ a, law μ (fun ω => (X ω, Z ω)) (a, c) = law μ Z c := by
  unfold law
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun ω _ => ?_)
  by_cases hZ : Z ω = c
  · simp [hZ]
  · simp [hZ]

/-- Summing out the middle component of a law. -/
theorem sum_law_mid [Fintype β] (μ : FinProb Ω) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) (a : α)
    (c : γ) :
    ∑ b, law μ (fun ω => (X ω, Y ω, Z ω)) (a, b, c) = law μ (fun ω => (X ω, Z ω)) (a, c) := by
  unfold law
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun ω _ => ?_)
  by_cases hX : X ω = a
  · by_cases hZ : Z ω = c
    · simp [hX, hZ]
    · simp [hZ]
  · simp [hX]

/-- If, for each value of `Z`, the law of `(X, Y, Z)` is a product, then `I(X; Y | Z) = 0`. -/
theorem cmi_zero_of_prod [Fintype α] [Fintype β] (μ : FinProb Ω) (X : Ω → α) (Y : Ω → β)
    (Z : Ω → γ) (hfac : ∀ c, ∃ F : α → ℝ, ∃ G : β → ℝ, ∀ a b,
      law μ (fun ω => (X ω, Y ω, Z ω)) (a, b, c) = F a * G b) :
    cmi μ X Y Z = 0 := by
  apply cmi_eq_zero_of_factor
  intro a b c
  obtain ⟨F, G, hFG⟩ := hfac c
  have hXZ : law μ (fun ω => (X ω, Z ω)) (a, c) = F a * ∑ b', G b' := by
    rw [← sum_law_mid μ X Y Z a c, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun b' _ => hFG a b')
  have hYZ : law μ (fun ω => (Y ω, Z ω)) (b, c) = (∑ a', F a') * G b := by
    rw [← sum_law_fst μ X (fun ω => (Y ω, Z ω)) (b, c), Finset.sum_mul]
    exact Finset.sum_congr rfl (fun a' _ => hFG a' b)
  have hZ : law μ Z c = (∑ a', F a') * ∑ b', G b' := by
    rw [← sum_law_fst μ Y Z c, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun b' _ => ?_)
    rw [← sum_law_fst μ X (fun ω => (Y ω, Z ω)) (b', c), Finset.sum_mul]
    exact Finset.sum_congr rfl (fun a' _ => hFG a' b')
  rw [hFG a b, hXZ, hYZ, hZ]
  ring

/-- Summing over pairs with the second entry fixed. -/
theorem sum_snd_eq {A B : Type*} [Fintype A] [Fintype B] [DecidableEq B] (g : A × B → ℝ)
    (b0 : B) : ∑ p : A × B, (if p.2 = b0 then g p else 0) = ∑ x, g (x, b0) := by
  rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl (fun x _ => Fintype.sum_ite_eq' b0 (fun y => g (x, y)))

end Marg

/-- The record after one more round. -/
theorem record_succ (D : Discussion 2 2 n L) (s t : Fin n → Fin 2) (i : Fin D.coinsA)
    (j : Fin D.coinsB) (k : ℕ) :
    D.record s t i j (k + 1) =
      (if Even k then D.sayA s i (D.record s t i j k) else D.sayB t j (D.record s t i j k)) ::
        D.record s t i j k := rfl

/-- One if `h` has `k` messages and Alice's among them are those she sends on `(s, i)`. -/
def indA (D : Discussion 2 2 n L) (s : Fin n → Fin 2) (i : Fin D.coinsA) :
    ℕ → List (Fin D.size) → ℝ
  | 0, [] => 1
  | 0, _ :: _ => 0
  | _ + 1, [] => 0
  | k + 1, m :: h =>
    indA D s i k h * (if Even k then (if m = D.sayA s i h then (1 : ℝ) else 0) else 1)

/-- One if `h` has `k` messages and Bob's among them are those he sends on `(t, j)`. -/
def indB (D : Discussion 2 2 n L) (t : Fin n → Fin 2) (j : Fin D.coinsB) :
    ℕ → List (Fin D.size) → ℝ
  | 0, [] => 1
  | 0, _ :: _ => 0
  | _ + 1, [] => 0
  | k + 1, m :: h =>
    indB D t j k h * (if Even k then 1 else (if m = D.sayB t j h then (1 : ℝ) else 0))

theorem indA_succ (D : Discussion 2 2 n L) (s : Fin n → Fin 2) (i : Fin D.coinsA) (k : ℕ)
    (m : Fin D.size) (h : List (Fin D.size)) :
    indA D s i (k + 1) (m :: h) =
      indA D s i k h * (if Even k then (if m = D.sayA s i h then (1 : ℝ) else 0) else 1) :=
  rfl

theorem indB_succ (D : Discussion 2 2 n L) (t : Fin n → Fin 2) (j : Fin D.coinsB) (k : ℕ)
    (m : Fin D.size) (h : List (Fin D.size)) :
    indB D t j (k + 1) (m :: h) =
      indB D t j k h * (if Even k then 1 else (if m = D.sayB t j h then (1 : ℝ) else 0)) :=
  rfl

/-- The record is `h` exactly on a rectangle: a condition on `(s, i)` times one on `(t, j)`. -/
theorem rect (D : Discussion 2 2 n L) (s t : Fin n → Fin 2) (i : Fin D.coinsA)
    (j : Fin D.coinsB) (k : ℕ) (h : List (Fin D.size)) :
    (if D.record s t i j k = h then (1 : ℝ) else 0) = indA D s i k h * indB D t j k h := by
  induction k generalizing h with
  | zero =>
    cases h with
    | nil => simp [Discussion.record, indA, indB]
    | cons _ _ => simp [Discussion.record, indA, indB]
  | succ k ih =>
    cases h with
    | nil => simp [record_succ, indA, indB]
    | cons m h =>
      rw [record_succ, indA_succ, indB_succ, mul_mul_mul_comm, ← ih h]
      by_cases hR : D.record s t i j k = h
      · subst hR
        by_cases he : Even k
        · by_cases hm : m = D.sayA s i (D.record s t i j k)
          · simp [he, hm]
          · simp [he, hm, Ne.symm hm]
        · by_cases hm : m = D.sayB t j (D.record s t i j k)
          · simp [he, hm]
          · simp [he, hm, Ne.symm hm]
      · have hne : ¬ ((if Even k then D.sayA s i (D.record s t i j k)
            else D.sayB t j (D.record s t i j k)) :: D.record s t i j k = m :: h) :=
          fun hc => hR (List.cons.inj hc).2
        rw [ite_eq_right hne, ite_eq_right hR, zero_mul]

theorem w_eq (D : Discussion 2 2 n L) (s t l : Fin n → Fin 2) (i : Fin D.coinsA)
    (j : Fin D.coinsB) (z : Fin n → Fin 3) (js : Fin n → Fin 2) :
    (μ D).w ((s, t, l, i, j), (z, js)) = (∏ r, Qv (s r) (t r) (l r)) / (D.coinsA * D.coinsB) *
      ∏ r, (WZ (l r) (z r) * WJ (l r) (js r)) := rfl

theorem sum_src (D : Discussion 2 2 n L) (f : Src D → ℝ) :
    ∑ ω₁ : Src D, f ω₁ = ∑ s : Fin n → Fin 2, ∑ t : Fin n → Fin 2, ∑ l : Fin n → Fin 2,
      ∑ i : Fin D.coinsA, ∑ j : Fin D.coinsB, f (s, t, l, i, j) := by
  simp only [Fintype.sum_prod_type]

/-- Summing out Eve's symbols. -/
theorem sum_WZ (l js : Fin n → Fin 2) :
    ∑ z : Fin n → Fin 3, ∏ r, (WZ (l r) (z r) * WJ (l r) (js r)) = ∏ r, WJ (l r) (js r) := by
  have h1 : ∑ z : Fin n → Fin 3, ∏ r, (WZ (l r) (z r) * WJ (l r) (js r)) =
      ∏ r, ∑ x : Fin 3, WZ (l r) x * WJ (l r) (js r) :=
    (Fintype.prod_sum (fun r (x : Fin 3) => WZ (l r) x * WJ (l r) (js r))).symm
  rw [h1]
  refine Finset.prod_congr rfl (fun r _ => ?_)
  rw [← Finset.sum_mul, WZ_sum, one_mul]

/-- Summing out the latent bits (`decouple` on each coordinate). -/
theorem sum_lat (s t js : Fin n → Fin 2) :
    ∑ l : Fin n → Fin 2, (∏ r, Qv (s r) (t r) (l r)) * ∏ r, WJ (l r) (js r) =
      (∏ r, αJ (js r) (s r)) * ∏ r, βJ (js r) (t r) := by
  have h1 : ∀ l : Fin n → Fin 2, (∏ r, Qv (s r) (t r) (l r)) * ∏ r, WJ (l r) (js r) =
      ∏ r, (Qv (s r) (t r) (l r) * WJ (l r) (js r)) := fun l => Finset.prod_mul_distrib.symm
  have h2 : ∑ l : Fin n → Fin 2, ∏ r, (Qv (s r) (t r) (l r) * WJ (l r) (js r)) =
      ∏ r, ∑ x : Fin 2, Qv (s r) (t r) x * WJ x (js r) :=
    (Fintype.prod_sum (fun r (x : Fin 2) => Qv (s r) (t r) x * WJ x (js r))).symm
  rw [Finset.sum_congr rfl (fun l _ => h1 l), h2, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl (fun r _ => decouple (s r) (t r) (js r))

/-- For a fixed source point, sum over Eve's symbols and the auxiliary symbols. -/
theorem inner_eq (D : Discussion 2 2 n L) (a b : Fin L) (js : Fin n → Fin 2)
    (h : List (Fin D.size)) (s t l : Fin n → Fin 2) (i : Fin D.coinsA) (j : Fin D.coinsB) :
    ∑ p : (Fin n → Fin 3) × (Fin n → Fin 2),
      (if (K D ((s, t, l, i, j), p), Kb D ((s, t, l, i, j), p),
          (Jv D ((s, t, l, i, j), p), Hr D ((s, t, l, i, j), p))) = (a, b, (js, h))
        then (μ D).w ((s, t, l, i, j), p) else 0) =
    ((if D.record s t i j D.rounds = h then (1 : ℝ) else 0) *
      (if D.keyA s i h = a then (1 : ℝ) else 0) * (if D.keyB t j h = b then (1 : ℝ) else 0)) *
      ((∏ r, Qv (s r) (t r) (l r)) * (∏ r, WJ (l r) (js r)) / (D.coinsA * D.coinsB)) := by
  have hpt : ∀ p : (Fin n → Fin 3) × (Fin n → Fin 2),
      (if (K D ((s, t, l, i, j), p), Kb D ((s, t, l, i, j), p),
          (Jv D ((s, t, l, i, j), p), Hr D ((s, t, l, i, j), p))) = (a, b, (js, h))
        then (μ D).w ((s, t, l, i, j), p) else 0) =
      ((if D.record s t i j D.rounds = h then (1 : ℝ) else 0) *
        (if D.keyA s i h = a then (1 : ℝ) else 0) * (if D.keyB t j h = b then (1 : ℝ) else 0)) *
        (if p.2 = js then (μ D).w ((s, t, l, i, j), p) else 0) := by
    intro p
    show (if (D.keyA s i (D.record s t i j D.rounds), D.keyB t j (D.record s t i j D.rounds),
        (p.2, D.record s t i j D.rounds)) = (a, b, (js, h))
      then (μ D).w ((s, t, l, i, j), p) else 0) = _
    by_cases hr : D.record s t i j D.rounds = h
    · rw [hr]
      by_cases ha : D.keyA s i h = a
      · by_cases hb : D.keyB t j h = b
        · by_cases hj : p.2 = js
          · simp [ha, hb, hj]
          · simp [ha, hb, hj]
        · simp [ha, hb]
      · simp [ha]
    · have hne : ¬ ((D.keyA s i (D.record s t i j D.rounds),
          D.keyB t j (D.record s t i j D.rounds), (p.2, D.record s t i j D.rounds)) =
          (a, b, (js, h))) :=
        fun hc => hr (congrArg
          (fun q : Fin L × Fin L × (Fin n → Fin 2) × List (Fin D.size) => q.2.2.2) hc)
      rw [ite_eq_right hne, ite_eq_right hr]
      ring
  rw [Finset.sum_congr rfl (fun p _ => hpt p), ← Finset.mul_sum, sum_snd_eq]
  simp only [w_eq]
  rw [← Finset.mul_sum, sum_WZ]
  ring

/-- The law of `(K, Kb, Jⁿ, H)`, with the latent bits and Eve's symbols summed out. -/
theorem law_eq (D : Discussion 2 2 n L) (a b : Fin L) (js : Fin n → Fin 2)
    (h : List (Fin D.size)) :
    law (μ D) (fun ω => (K D ω, Kb D ω, (Jv D ω, Hr D ω))) (a, b, (js, h)) =
      ∑ s : Fin n → Fin 2, ∑ t : Fin n → Fin 2, ∑ i : Fin D.coinsA, ∑ j : Fin D.coinsB,
        (if D.record s t i j D.rounds = h then (1 : ℝ) else 0) *
          (if D.keyA s i h = a then (1 : ℝ) else 0) * (if D.keyB t j h = b then (1 : ℝ) else 0) *
          ((∏ r, αJ (js r) (s r)) * (∏ r, βJ (js r) (t r)) / (D.coinsA * D.coinsB)) := by
  calc law (μ D) (fun ω => (K D ω, Kb D ω, (Jv D ω, Hr D ω))) (a, b, (js, h))
      = ∑ ω₁ : Src D, ∑ p : (Fin n → Fin 3) × (Fin n → Fin 2),
          (if (K D (ω₁, p), Kb D (ω₁, p), (Jv D (ω₁, p), Hr D (ω₁, p))) = (a, b, (js, h))
            then (μ D).w (ω₁, p) else 0) := by
        unfold law
        exact Fintype.sum_prod_type _
    _ = ∑ s : Fin n → Fin 2, ∑ t : Fin n → Fin 2, ∑ l : Fin n → Fin 2, ∑ i : Fin D.coinsA,
          ∑ j : Fin D.coinsB,
          ((if D.record s t i j D.rounds = h then (1 : ℝ) else 0) *
            (if D.keyA s i h = a then (1 : ℝ) else 0) *
            (if D.keyB t j h = b then (1 : ℝ) else 0)) *
          ((∏ r, Qv (s r) (t r) (l r)) * (∏ r, WJ (l r) (js r)) / (D.coinsA * D.coinsB)) := by
        rw [sum_src]
        exact Finset.sum_congr rfl (fun s _ => Finset.sum_congr rfl (fun t _ =>
          Finset.sum_congr rfl (fun l _ => Finset.sum_congr rfl (fun i _ =>
            Finset.sum_congr rfl (fun j _ => inner_eq D a b js h s t l i j)))))
    _ = ∑ s : Fin n → Fin 2, ∑ t : Fin n → Fin 2, ∑ i : Fin D.coinsA, ∑ j : Fin D.coinsB,
          ∑ l : Fin n → Fin 2,
          ((if D.record s t i j D.rounds = h then (1 : ℝ) else 0) *
            (if D.keyA s i h = a then (1 : ℝ) else 0) *
            (if D.keyB t j h = b then (1 : ℝ) else 0)) *
          ((∏ r, Qv (s r) (t r) (l r)) * (∏ r, WJ (l r) (js r)) / (D.coinsA * D.coinsB)) := by
        refine Finset.sum_congr rfl (fun s _ => Finset.sum_congr rfl (fun t _ => ?_))
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = ∑ s : Fin n → Fin 2, ∑ t : Fin n → Fin 2, ∑ i : Fin D.coinsA, ∑ j : Fin D.coinsB,
          (if D.record s t i j D.rounds = h then (1 : ℝ) else 0) *
          (if D.keyA s i h = a then (1 : ℝ) else 0) * (if D.keyB t j h = b then (1 : ℝ) else 0) *
          ((∏ r, αJ (js r) (s r)) * (∏ r, βJ (js r) (t r)) / (D.coinsA * D.coinsB)) := by
        refine Finset.sum_congr rfl (fun s _ => Finset.sum_congr rfl (fun t _ =>
          Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))))
        rw [← Finset.mul_sum, ← Finset.sum_div, sum_lat]

/-- Alice's factor of the law of `(K, Kb, Jⁿ, H)` at `(a, b, js, h)`. -/
def Fa (D : Discussion 2 2 n L) (js : Fin n → Fin 2) (h : List (Fin D.size)) (a : Fin L) : ℝ :=
  ∑ s : Fin n → Fin 2, ∑ i : Fin D.coinsA, indA D s i D.rounds h *
    (if D.keyA s i h = a then (1 : ℝ) else 0) * ((∏ r, αJ (js r) (s r)) / D.coinsA)

/-- Bob's factor of the law of `(K, Kb, Jⁿ, H)` at `(a, b, js, h)`. -/
def Gb (D : Discussion 2 2 n L) (js : Fin n → Fin 2) (h : List (Fin D.size)) (b : Fin L) : ℝ :=
  ∑ t : Fin n → Fin 2, ∑ j : Fin D.coinsB, indB D t j D.rounds h *
    (if D.keyB t j h = b then (1 : ℝ) else 0) * ((∏ r, βJ (js r) (t r)) / D.coinsB)

/-- The law of `(K, Kb, Jⁿ, H)` at `(a, b, js, h)` is Alice's factor times Bob's. -/
theorem law_factor (D : Discussion 2 2 n L) (a b : Fin L) (js : Fin n → Fin 2)
    (h : List (Fin D.size)) :
    law (μ D) (fun ω => (K D ω, Kb D ω, (Jv D ω, Hr D ω))) (a, b, (js, h)) =
      Fa D js h a * Gb D js h b := by
  rw [law_eq]
  simp only [Fa, Gb, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl (fun s _ => Finset.sum_congr rfl (fun t _ =>
    Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))))
  rw [rect]
  ring

end ProtocolAux

theorem condIndep (D : Discussion 2 2 n L) :
    cmi (μ D) (K D) (Kb D) (fun ω => (Jv D ω, Hr D ω)) = 0 := by
  apply ProtocolAux.cmi_zero_of_prod
  rintro ⟨js, h⟩
  exact ⟨ProtocolAux.Fa D js h, ProtocolAux.Gb D js h,
    fun a b => ProtocolAux.law_factor D a b js h⟩

end E18
