module

public import E18.FormFin

/-!
# Public discussion does not create conditional mutual information

In a formation discussion that starts from a key uniform on `Fin K`, Alice's and Bob's outputs have
conditional mutual information at most `log K` given the public record (`FormDisc.cmi_le`). Each
message is a function of one party's key, coin and the record so far, so sending it does not raise
the conditional mutual information of the two parties' whole knowledge given the record; at the
start that is `I(K, coin A; K, coin B) = log K`.
-/

open Finset

@[expose] public noncomputable section
namespace E18

variable {x y N K : ℕ}

namespace FormBoundAux

section Gen

variable {Ω : Type*} [Fintype Ω]
variable {α β γ δ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq δ]

/-- `I(X; Y | Z) = H(X,Z) − H(Z) − H(X,Y,Z) + H(Y,Z)`. -/
theorem cmi_eq_ent (μ : FinProb Ω) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    cmi μ X Y Z = ent μ (fun ω => (X ω, Z ω)) - ent μ Z - ent μ (fun ω => (X ω, Y ω, Z ω)) +
      ent μ (fun ω => (Y ω, Z ω)) := by
  simp only [cmi, condEnt]
  ring

/-- `I(X; Y | Z) = I(Y; X | Z)`. -/
theorem cmi_comm (μ : FinProb Ω) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    cmi μ X Y Z = cmi μ Y X Z := by
  have h : ent μ (fun ω => (X ω, Y ω, Z ω)) = ent μ (fun ω => (Y ω, X ω, Z ω)) :=
    ent_congr μ _ _ (fun t => (t.2.1, t.1, t.2.2)) (fun t => (t.2.1, t.1, t.2.2))
      (fun _ => rfl) (fun _ => rfl)
  rw [cmi_eq_ent, cmi_eq_ent, h]
  ring

/-- Data processing in the first variable: if `X` is a function of `(A, Z)`, then
`I(X; B | Z) ≤ I(A; B | Z)`. -/
theorem cmi_le_left (μ : FinProb Ω) (A : Ω → α) (X : Ω → δ) (B : Ω → β) (Z : Ω → γ)
    (hX : ∀ ω ω', A ω = A ω' → Z ω = Z ω' → X ω = X ω') :
    cmi μ X B Z ≤ cmi μ A B Z := by
  have hn := cmi_nonneg μ A B (fun ω => (X ω, Z ω))
  have e1 : ent μ (fun ω => (A ω, X ω, Z ω)) = ent μ (fun ω => (A ω, Z ω)) :=
    InfoAux.ent_congr_fib μ _ _ (fun ω ω' => by
      have := hX ω ω'
      simp only [Prod.mk.injEq]
      tauto)
  have e2 : ent μ (fun ω => (A ω, B ω, X ω, Z ω)) = ent μ (fun ω => (A ω, B ω, Z ω)) :=
    InfoAux.ent_congr_fib μ _ _ (fun ω ω' => by
      have := hX ω ω'
      simp only [Prod.mk.injEq]
      tauto)
  have e3 : ent μ (fun ω => (B ω, X ω, Z ω)) = ent μ (fun ω => (X ω, B ω, Z ω)) :=
    ent_congr μ _ _ (fun t => (t.2.1, t.1, t.2.2)) (fun t => (t.2.1, t.1, t.2.2))
      (fun _ => rfl) (fun _ => rfl)
  simp only [cmi_eq_ent] at hn ⊢
  linarith

/-- Data processing in the second variable. -/
theorem cmi_le_right (μ : FinProb Ω) (A : Ω → α) (B : Ω → β) (Y : Ω → δ) (Z : Ω → γ)
    (hY : ∀ ω ω', B ω = B ω' → Z ω = Z ω' → Y ω = Y ω') :
    cmi μ A Y Z ≤ cmi μ A B Z := by
  rw [cmi_comm μ A Y Z, cmi_comm μ A B Z]
  exact cmi_le_left μ B Y A Z hY

/-- Conditioning on a finer variable `Z'` that is a function of `(A, Z)` does not raise
`I(A; B | ·)`. -/
theorem cmi_cond_le (μ : FinProb Ω) (A : Ω → α) (B : Ω → β) (Z : Ω → γ) (Z' : Ω → δ)
    (hZ : ∀ ω ω', Z' ω = Z' ω' → Z ω = Z ω')
    (hA : ∀ ω ω', A ω = A ω' → Z ω = Z ω' → Z' ω = Z' ω') :
    cmi μ A B Z' ≤ cmi μ A B Z := by
  have hn := cmi_nonneg μ Z' B Z
  have e1 : ent μ (fun ω => (Z' ω, Z ω)) = ent μ Z' :=
    InfoAux.ent_congr_fib μ _ _ (fun ω ω' => by
      have := hZ ω ω'
      simp only [Prod.mk.injEq]
      tauto)
  have e2 : ent μ (fun ω => (Z' ω, B ω, Z ω)) = ent μ (fun ω => (B ω, Z' ω)) :=
    InfoAux.ent_congr_fib μ _ _ (fun ω ω' => by
      have := hZ ω ω'
      simp only [Prod.mk.injEq]
      tauto)
  have e3 : ent μ (fun ω => (A ω, Z' ω)) = ent μ (fun ω => (A ω, Z ω)) :=
    InfoAux.ent_congr_fib μ _ _ (fun ω ω' => by
      have := hZ ω ω'
      have := hA ω ω'
      simp only [Prod.mk.injEq]
      tauto)
  have e4 : ent μ (fun ω => (A ω, B ω, Z' ω)) = ent μ (fun ω => (A ω, B ω, Z ω)) :=
    InfoAux.ent_congr_fib μ _ _ (fun ω ω' => by
      have := hZ ω ω'
      have := hA ω ω'
      simp only [Prod.mk.injEq]
      tauto)
  simp only [cmi_eq_ent] at hn ⊢
  linarith

/-- Conditioning on a finer variable `Z'` that is a function of `(B, Z)` does not raise
`I(A; B | ·)`. -/
theorem cmi_cond_le' (μ : FinProb Ω) (A : Ω → α) (B : Ω → β) (Z : Ω → γ) (Z' : Ω → δ)
    (hZ : ∀ ω ω', Z' ω = Z' ω' → Z ω = Z ω')
    (hB : ∀ ω ω', B ω = B ω' → Z ω = Z ω' → Z' ω = Z' ω') :
    cmi μ A B Z' ≤ cmi μ A B Z := by
  rw [cmi_comm μ A B Z', cmi_comm μ A B Z]
  exact cmi_cond_le μ B A Z Z' hZ hB

end Gen

theorem record_zero (D : FormDisc x y N K) (k : Fin K) (i : Fin D.coinsA) (j : Fin D.coinsB) :
    D.record k i j 0 = [] := rfl

theorem record_succ (D : FormDisc x y N K) (k : Fin K) (i : Fin D.coinsA) (j : Fin D.coinsB)
    (m : ℕ) :
    D.record k i j (m + 1) =
      (if Even m then D.sayA k i (D.record k i j m) else D.sayB k j (D.record k i j m)) ::
        D.record k i j m := rfl

/-- One more message does not raise `I(key, coin A; key, coin B | record)`. -/
theorem step (D : FormDisc x y N K) (hK : 0 < K) (m : ℕ) :
    cmi (D.prob hK) (fun ω => (ω.1, ω.2.1)) (fun ω => (ω.1, ω.2.2))
        (fun ω => D.record ω.1 ω.2.1 ω.2.2 (m + 1)) ≤
      cmi (D.prob hK) (fun ω => (ω.1, ω.2.1)) (fun ω => (ω.1, ω.2.2))
        (fun ω => D.record ω.1 ω.2.1 ω.2.2 m) := by
  have hZ : ∀ ω ω' : Fin K × Fin D.coinsA × Fin D.coinsB,
      D.record ω.1 ω.2.1 ω.2.2 (m + 1) = D.record ω'.1 ω'.2.1 ω'.2.2 (m + 1) →
        D.record ω.1 ω.2.1 ω.2.2 m = D.record ω'.1 ω'.2.1 ω'.2.2 m := by
    intro ω ω' h
    rw [record_succ, record_succ] at h
    exact (List.cons.inj h).2
  by_cases hm : Even m
  · refine cmi_cond_le _ _ _ _ _ hZ ?_
    rintro ⟨k, i, j⟩ ⟨k', i', j'⟩ hA h
    simp only [Prod.mk.injEq] at hA h ⊢
    obtain ⟨rfl, rfl⟩ := hA
    rw [record_succ, record_succ, ite_eq_left hm, ite_eq_left hm, h]
  · refine cmi_cond_le' _ _ _ _ _ hZ ?_
    rintro ⟨k, i, j⟩ ⟨k', i', j'⟩ hB h
    simp only [Prod.mk.injEq] at hB h ⊢
    obtain ⟨rfl, rfl⟩ := hB
    rw [record_succ, record_succ, ite_eq_right hm, ite_eq_right hm, h]

theorem law_triple (D : FormDisc x y N K) (hK : 0 < K) (a : Fin D.coinsA) (b : Fin D.coinsB)
    (c : Fin K) :
    law (D.prob hK) (fun ω => (ω.2.1, ω.2.2, ω.1)) (a, b, c) = D.wA a * D.wB b / K := by
  unfold law
  rw [Finset.sum_eq_single (c, a, b)]
  · rw [ite_eq_left rfl]
    rfl
  · rintro ⟨k, i, j⟩ - hne
    refine ite_eq_right (fun h => hne ?_)
    simp only [Prod.mk.injEq] at h ⊢
    tauto
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem law_key (D : FormDisc x y N K) (hK : 0 < K) (c : Fin K) :
    law (D.prob hK) (fun ω => ω.1) c = 1 / K := by
  unfold law
  simp only [FormDisc.prob, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single c]
  · simp only [ite_true, ← Finset.sum_div, ← Finset.mul_sum, D.wB_sum, mul_one, D.wA_sum]
  · intro k _ hne
    simp [hne]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem law_keyA (D : FormDisc x y N K) (hK : 0 < K) (a : Fin D.coinsA) (c : Fin K) :
    law (D.prob hK) (fun ω => (ω.2.1, ω.1)) (a, c) = D.wA a / K := by
  unfold law
  simp only [FormDisc.prob, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single c]
  · rw [Finset.sum_eq_single a]
    · simp only [ite_true, ← Finset.sum_div, ← Finset.mul_sum, D.wB_sum, mul_one]
    · intro i _ hne
      simp [hne]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · intro k _ hne
    simp [hne]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem law_keyB (D : FormDisc x y N K) (hK : 0 < K) (b : Fin D.coinsB) (c : Fin K) :
    law (D.prob hK) (fun ω => (ω.2.2, ω.1)) (b, c) = D.wB b / K := by
  unfold law
  simp only [FormDisc.prob, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single c]
  · simp only [Prod.mk.injEq, and_true]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, ← Finset.sum_div, ← Finset.sum_mul,
      D.wA_sum, one_mul]
  · intro k _ hne
    simp [hne]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Before any message, `I(key, coin A; key, coin B) ≤ log K`. -/
theorem base (D : FormDisc x y N K) (hK : 0 < K) :
    cmi (D.prob hK) (fun ω => (ω.1, ω.2.1)) (fun ω => (ω.1, ω.2.2))
        (fun ω => D.record ω.1 ω.2.1 ω.2.2 0) ≤ Real.log K := by
  set μ := D.prob hK
  have hind : cmi μ (fun ω => ω.2.1) (fun ω => ω.2.2) (fun ω => ω.1) = 0 := by
    refine cmi_eq_zero_of_factor μ _ _ _ (fun a b c => ?_)
    rw [law_triple, law_key, law_keyA, law_keyB]
    ring
  have e1 : ent μ (fun ω => ((ω.1, ω.2.1), D.record ω.1 ω.2.1 ω.2.2 0)) =
      ent μ (fun ω => (ω.2.1, ω.1)) :=
    InfoAux.ent_congr_fib μ _ _ (fun ω ω' => by
      simp only [Prod.mk.injEq, record_zero, and_true]
      tauto)
  have e2 : ent μ (fun ω => D.record ω.1 ω.2.1 ω.2.2 0) = 0 :=
    InfoAux.ent_const μ ([] : List (Fin D.size))
  have e3 : ent μ (fun ω => ((ω.1, ω.2.1), (ω.1, ω.2.2), D.record ω.1 ω.2.1 ω.2.2 0)) =
      ent μ (fun ω => (ω.2.1, ω.2.2, ω.1)) :=
    InfoAux.ent_congr_fib μ _ _ (fun ω ω' => by
      simp only [Prod.mk.injEq, record_zero, and_true]
      tauto)
  have e4 : ent μ (fun ω => ((ω.1, ω.2.2), D.record ω.1 ω.2.1 ω.2.2 0)) =
      ent μ (fun ω => (ω.2.2, ω.1)) :=
    InfoAux.ent_congr_fib μ _ _ (fun ω ω' => by
      simp only [Prod.mk.injEq, record_zero, and_true]
      tauto)
  have hk : ent μ (fun ω => ω.1) ≤ Real.log K := by
    have h := ent_le_log_card μ (fun ω : Fin K × Fin D.coinsA × Fin D.coinsB => ω.1)
    rwa [Fintype.card_fin] at h
  rw [cmi_eq_ent] at hind ⊢
  rw [e1, e2, e3, e4]
  linarith

end FormBoundAux

open FormBoundAux in
/-- `I(X'; Y' | C) ≤ log K` for a formation discussion from a key uniform on `Fin K`. -/
theorem FormDisc.cmi_le (D : FormDisc x y N K) (hK : 0 < K) :
    cmi (D.prob hK) D.xA D.yB D.hist ≤ Real.log K := by
  have all : ∀ m, cmi (D.prob hK) (fun ω => (ω.1, ω.2.1)) (fun ω => (ω.1, ω.2.2))
      (fun ω => D.record ω.1 ω.2.1 ω.2.2 m) ≤ Real.log K := by
    intro m
    induction m with
    | zero => exact base D hK
    | succ m ih => exact (step D hK m).trans ih
  have h1 : cmi (D.prob hK) D.xA D.yB D.hist ≤
      cmi (D.prob hK) (fun ω => (ω.1, ω.2.1)) D.yB D.hist := by
    refine cmi_le_left _ _ _ _ _ (fun ω ω' hA hH => ?_)
    simp only [Prod.mk.injEq] at hA
    simp only [FormDisc.xA, hA.1, hA.2, hH]
  have h2 : cmi (D.prob hK) (fun ω => (ω.1, ω.2.1)) D.yB D.hist ≤
      cmi (D.prob hK) (fun ω => (ω.1, ω.2.1)) (fun ω => (ω.1, ω.2.2)) D.hist := by
    refine cmi_le_right _ _ _ _ _ (fun ω ω' hB hH => ?_)
    simp only [Prod.mk.injEq] at hB
    simp only [FormDisc.yB, hB.1, hB.2, hH]
  exact h1.trans (h2.trans (all D.rounds))

end E18
