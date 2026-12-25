module

public import E18.Defs

/-!
# The distribution of Pauwels, Gisin and Renner

`Pv` is the distribution of Table I of Pauwels–Gisin–Renner, "Bipartite bound information exists"
(arXiv:2607.25838 v2), in units of 1/36. Alice's and Bob's symbols are bits; Eve's symbol is `0`,
`1` or the erasure `2`.

It comes from a latent bit `L`: `Qv s t l` is the joint law of Alice's bit, Bob's bit and `L`, with
`P(L = 1 | s, t) = [[0, 1/2], [1/2, 1]]`. Eve's symbol is `L` through the binary erasure channel
`WZ` with erasure probability one half (`Pv_eq`). The same bit through the binary symmetric channel
`WJ` with crossover one fifth makes Alice's and Bob's bits independent (`decouple`): each slice is
the rank-one matrix `αJ j ⊗ βJ j`.
-/

open Finset

@[expose] public noncomputable section
namespace E18

/-- Table I of Pauwels–Gisin–Renner, in units of 1/36; Eve's erasure symbol is `2`. -/
def Pv (s t : Fin 2) (e : Fin 3) : ℝ :=
  (![![![5, 0, 5], ![2, 2, 4]], ![![2, 2, 4], ![0, 5, 5]]] : Fin 2 → Fin 2 → Fin 3 → ℝ) s t e / 36

/-- Alice's bit, Bob's bit and the latent bit, in units of 1/36. -/
def Qv (s t l : Fin 2) : ℝ :=
  (![![![10, 0], ![4, 4]], ![![4, 4], ![0, 10]]] : Fin 2 → Fin 2 → Fin 2 → ℝ) s t l / 36

/-- The binary erasure channel with erasure probability one half; the erasure is `2`. -/
def WZ (l : Fin 2) (z : Fin 3) : ℝ :=
  (![![1/2, 0, 1/2], ![0, 1/2, 1/2]] : Fin 2 → Fin 3 → ℝ) l z

/-- The binary symmetric channel with crossover probability one fifth. -/
def WJ (l j : Fin 2) : ℝ :=
  (![![4/5, 1/5], ![1/5, 4/5]] : Fin 2 → Fin 2 → ℝ) l j

/-- Alice's factor of the slice `J = j`. -/
def αJ (j s : Fin 2) : ℝ := (![![2, 1], ![1, 2]] : Fin 2 → Fin 2 → ℝ) j s

/-- Bob's factor of the slice `J = j`. -/
def βJ (j t : Fin 2) : ℝ := (![![4/36, 2/36], ![2/36, 4/36]] : Fin 2 → Fin 2 → ℝ) j t

namespace SourceAux

/-- The third entry of a vector of length three. -/
theorem vec3_two {α : Type*} (a b c : α) : (![a, b, c] : Fin 3 → α) 2 = c := rfl

/-- `fin_cases` writes the last element of `Fin 3` as `⟨2, h⟩`. -/
theorem fin3_two (h : 2 < 3) : (⟨2, h⟩ : Fin 3) = 2 := rfl

end SourceAux

theorem Pv_nonneg (s t : Fin 2) (e : Fin 3) : 0 ≤ Pv s t e := by
  fin_cases s <;> fin_cases t <;> fin_cases e <;>
    norm_num [Pv, Matrix.cons_val_zero', SourceAux.vec3_two, SourceAux.fin3_two]

theorem Pv_sum : ∑ s, ∑ t, ∑ e, Pv s t e = 1 := by
  simp only [Fin.sum_univ_two, Fin.sum_univ_three, Pv, Matrix.cons_val]
  norm_num

theorem Qv_nonneg (s t l : Fin 2) : 0 ≤ Qv s t l := by
  fin_cases s <;> fin_cases t <;> fin_cases l <;> norm_num [Qv, Matrix.cons_val_zero']

theorem Qv_sum : ∑ s, ∑ t, ∑ l, Qv s t l = 1 := by
  norm_num [Qv]

theorem WZ_nonneg (l : Fin 2) (z : Fin 3) : 0 ≤ WZ l z := by
  fin_cases l <;> fin_cases z <;>
    norm_num [WZ, Matrix.cons_val_zero', SourceAux.vec3_two, SourceAux.fin3_two]

theorem WZ_sum (l : Fin 2) : ∑ z, WZ l z = 1 := by
  fin_cases l <;> norm_num [Fin.sum_univ_three, WZ, Matrix.cons_val_zero', SourceAux.vec3_two]

theorem WJ_nonneg (l j : Fin 2) : 0 ≤ WJ l j := by
  fin_cases l <;> fin_cases j <;> norm_num [WJ, Matrix.cons_val_zero']

theorem WJ_sum (l : Fin 2) : ∑ j, WJ l j = 1 := by
  fin_cases l <;> norm_num [WJ, Matrix.cons_val_zero']

/-- Eve's symbol is the latent bit through the erasure channel. -/
theorem Pv_eq (s t : Fin 2) (e : Fin 3) : Pv s t e = ∑ l, Qv s t l * WZ l e := by
  fin_cases s <;> fin_cases t <;> fin_cases e <;> norm_num [Pv, Qv, WZ, Matrix.cons_val_zero',
    SourceAux.vec3_two, SourceAux.fin3_two]

/-- Given the latent bit through the symmetric channel, Alice's and Bob's bits are independent. -/
theorem decouple (s t j : Fin 2) : ∑ l, Qv s t l * WJ l j = αJ j s * βJ j t := by
  fin_cases s <;> fin_cases t <;> fin_cases j <;>
    norm_num [Qv, WJ, αJ, βJ, Matrix.cons_val_zero']

namespace SourceAux

/-- Eve's processed table at one output `w`, with `c e = C e w`: the entry `(0, 0)` is
`5u/36` with `u = c 0 + c 2`. -/
theorem q00 (c : Fin 3 → ℝ) : ∑ e, Pv 0 0 e * c e = 5 / 36 * (c 0 + c 2) := by
  simp only [Fin.sum_univ_three, Pv, Matrix.cons_val]
  ring

/-- The entry `(0, 1)` is `2(u + v)/36` with `v = c 1 + c 2`. -/
theorem q01 (c : Fin 3 → ℝ) : ∑ e, Pv 0 1 e * c e = 2 / 36 * (c 0 + c 2 + (c 1 + c 2)) := by
  simp only [Fin.sum_univ_three, Pv, Matrix.cons_val]
  ring

/-- The entry `(1, 0)` is `2(u + v)/36`. -/
theorem q10 (c : Fin 3 → ℝ) : ∑ e, Pv 1 0 e * c e = 2 / 36 * (c 0 + c 2 + (c 1 + c 2)) := by
  simp only [Fin.sum_univ_three, Pv, Matrix.cons_val]
  ring

/-- The entry `(1, 1)` is `5v/36`. -/
theorem q11 (c : Fin 3 → ℝ) : ∑ e, Pv 1 1 e * c e = 5 / 36 * (c 1 + c 2) := by
  simp only [Fin.sum_univ_three, Pv, Matrix.cons_val]
  ring

/-- Independence at `s = t = 0` says `q00 q11 = q01 q10`, i.e. `25uv = 4(u + v)²`, i.e.
`(4u − v)(u − 4v) = 0`. -/
theorem dich_alg (q : Fin 2 → Fin 2 → ℝ) (u v : ℝ) (h00 : q 0 0 = 5 / 36 * u)
    (h01 : q 0 1 = 2 / 36 * (u + v)) (h10 : q 1 0 = 2 / 36 * (u + v))
    (h11 : q 1 1 = 5 / 36 * v)
    (h : q 0 0 * ∑ s, ∑ t, q s t = (∑ t, q 0 t) * ∑ s, q s 0) :
    v = 4 * u ∨ u = 4 * v := by
  simp only [Fin.sum_univ_two, h00, h01, h10, h11] at h
  have h2 : (4 * u - v) * (u - 4 * v) = 0 := by linear_combination (-1296) * h
  rcases mul_eq_zero.1 h2 with h3 | h3
  · left
    linarith
  · right
    linarith

/-- Summing the relation `f + h = 4 (g + h)` over a set. -/
theorem sum_rel {k : ℕ} (s : Finset (Fin k)) (f g h : Fin k → ℝ)
    (hfg : ∀ w ∈ s, f w + h w = 4 * (g w + h w)) :
    ∑ w ∈ s, f w + ∑ w ∈ s, h w = 4 * (∑ w ∈ s, g w + ∑ w ∈ s, h w) := by
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl hfg

/-- The outputs cannot split into a part with `v = 4u` and a part with `u = 4v`: with
`U = ∑_s u` and `V = ∑_t v`, the row sums give `U + 4V = 2 = 4U + V`, so `U = V = 2/5`, and
then `∑_s c ≥ 3/5` and `∑_t c ≥ 3/5`, while `∑ c = 1`. -/
theorem no_split {k : ℕ} (C : Fin 3 → Fin k → ℝ) (hC0 : ∀ e w, 0 ≤ C e w)
    (hC1 : ∀ e, ∑ w, C e w = 1) (s t : Finset (Fin k))
    (hst : ∀ f : Fin k → ℝ, ∑ w ∈ s, f w + ∑ w ∈ t, f w = ∑ w, f w)
    (hs : ∀ w ∈ s, C 1 w + C 2 w = 4 * (C 0 w + C 2 w))
    (ht : ∀ w ∈ t, C 0 w + C 2 w = 4 * (C 1 w + C 2 w)) : False := by
  have hS := sum_rel s (C 1) (C 0) (C 2) hs
  have hT := sum_rel t (C 0) (C 1) (C 2) ht
  have h0 := hst (C 0)
  have h1 := hst (C 1)
  have h2 := hst (C 2)
  have n0 : 0 ≤ ∑ w ∈ s, C 0 w := Finset.sum_nonneg fun w _ => hC0 0 w
  have n1 : 0 ≤ ∑ w ∈ t, C 1 w := Finset.sum_nonneg fun w _ => hC0 1 w
  linarith [hC1 0, hC1 1, hC1 2]

end SourceAux

/-- Eve can process her symbol so that `X` and `Y` become independent given the result. -/
def explainedByEve {x y z : ℕ} (P : Fin x → Fin y → Fin z → ℝ) : Prop :=
  ∃ (k : ℕ) (C : Fin z → Fin k → ℝ), (∀ e w, 0 ≤ C e w) ∧ (∀ e, ∑ w, C e w = 1) ∧
    let Q := fun s t w => ∑ e, P s t e * C e w
    ∀ s t w, Q s t w * ∑ s', ∑ t', Q s' t' w = (∑ t', Q s t' w) * ∑ s', Q s' t w

/-- Eve cannot make Alice's and Bob's bits independent by processing her symbol. -/
theorem not_explainedByEve : ¬ explainedByEve Pv := by
  rintro ⟨k, C, hC0, hC1, hQ⟩
  have hd : ∀ w, C 1 w + C 2 w = 4 * (C 0 w + C 2 w) ∨
      C 0 w + C 2 w = 4 * (C 1 w + C 2 w) := fun w =>
    SourceAux.dich_alg (fun s t => ∑ e, Pv s t e * C e w) (C 0 w + C 2 w) (C 1 w + C 2 w)
      (SourceAux.q00 fun e => C e w) (SourceAux.q01 fun e => C e w)
      (SourceAux.q10 fun e => C e w) (SourceAux.q11 fun e => C e w) (hQ 0 0 w)
  exact SourceAux.no_split C hC0 hC1
    (Finset.univ.filter fun w => C 1 w + C 2 w = 4 * (C 0 w + C 2 w))
    (Finset.univ.filter fun w => ¬ C 1 w + C 2 w = 4 * (C 0 w + C 2 w))
    (fun f => Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun w => C 1 w + C 2 w = 4 * (C 0 w + C 2 w)) f)
    (fun w hw => (Finset.mem_filter.1 hw).2)
    (fun w hw => (hd w).resolve_left (Finset.mem_filter.1 hw).2)

end E18
