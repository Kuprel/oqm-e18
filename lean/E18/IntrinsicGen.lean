module

public import E18.Intrinsic

/-!
# Positive intrinsic information for channels to arbitrary measurable spaces

Let `κ` be a channel from Eve's symbol to a measurable space, `m` the law of its output and
`g_e = dκ_e/dm` (each `κ_e ≪ m`, `ac_out`). The slice of `(s, t)` has density
`∑_e Pv s t e · g_e` (`density_eq`), so at almost every output `w` the integrand of
`condMutualInfoGen` is the conditional mutual information of one slice with weights `g_e(w)`.
By `out_bound` it is at least `(9 g_⊥ − 2 ((g_0 + g_⊥) + (g_1 + g_⊥))) / 10⁹` at `w`
(`point_bound`), and these integrate to `(9 − 8) / 10⁹`, since each `g_e` integrates to
`κ_e(Ω) = 1`. The integrand is at most four times the total density in absolute value
(`cmi_abs`), so it is integrable.
-/

open Real MeasureTheory

universe u

@[expose] public noncomputable section
namespace E18
namespace IntrinsicGenAux

/-- One term of a mutual information is at most the total weight in absolute value. -/
theorem term_abs {p R C T : ℝ} (hp : 0 ≤ p) (hpR : p ≤ R) (hpC : p ≤ C) (hRT : R ≤ T)
    (hCT : C ≤ T) : |p * log (p * T / (R * C))| ≤ T := by
  rcases hp.eq_or_lt with h0 | hp'
  · rw [← h0, zero_mul, abs_zero]
    linarith
  · have hR : 0 < R := hp'.trans_le hpR
    have hC : 0 < C := hp'.trans_le hpC
    have hT : 0 < T := hR.trans_le hRT
    have hx : 0 < p * T / (R * C) := by positivity
    have hpp : p * p ≤ R * C := mul_le_mul hpR hpC hp hR.le
    rw [abs_le]
    constructor
    · have h1 := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos hx) hp
      have h2 : p * (1 - (p * T / (R * C))⁻¹) = p - R * C / T := by
        field_simp
      have h3 : R * C / T ≤ R := by
        rw [div_le_iff₀ hT]
        nlinarith
      linarith
    · have h1 := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hx) hp
      have h2 : p * (p * T / (R * C)) ≤ T := by
        rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
        nlinarith
      nlinarith

/-- The mutual information of one 2×2 slice is at most four times its total weight in absolute
value. -/
theorem cmi_abs (Q : Fin 2 → Fin 2 → Fin 1 → ℝ) (hQ : ∀ s t w, 0 ≤ Q s t w) :
    |condMutualInfo Q| ≤ 4 * ∑ s, ∑ t, Q s t 0 := by
  unfold condMutualInfo
  simp only [Fin.sum_univ_two, Fin.sum_univ_one]
  have ha := hQ 0 0 0
  have hb := hQ 0 1 0
  have hc := hQ 1 0 0
  have hd := hQ 1 1 0
  have t1 := term_abs (p := Q 0 0 0) (R := Q 0 0 0 + Q 0 1 0) (C := Q 0 0 0 + Q 1 0 0)
    (T := Q 0 0 0 + Q 0 1 0 + (Q 1 0 0 + Q 1 1 0)) ha (by linarith) (by linarith)
    (by linarith) (by linarith)
  have t2 := term_abs (p := Q 0 1 0) (R := Q 0 0 0 + Q 0 1 0) (C := Q 0 1 0 + Q 1 1 0)
    (T := Q 0 0 0 + Q 0 1 0 + (Q 1 0 0 + Q 1 1 0)) hb (by linarith) (by linarith)
    (by linarith) (by linarith)
  have t3 := term_abs (p := Q 1 0 0) (R := Q 1 0 0 + Q 1 1 0) (C := Q 0 0 0 + Q 1 0 0)
    (T := Q 0 0 0 + Q 0 1 0 + (Q 1 0 0 + Q 1 1 0)) hc (by linarith) (by linarith)
    (by linarith) (by linarith)
  have t4 := term_abs (p := Q 1 1 0) (R := Q 1 0 0 + Q 1 1 0) (C := Q 0 1 0 + Q 1 1 0)
    (T := Q 0 0 0 + Q 0 1 0 + (Q 1 0 0 + Q 1 1 0)) hd (by linarith) (by linarith)
    (by linarith) (by linarith)
  refine (abs_add_le _ _).trans ?_
  refine (add_le_add ((abs_add_le _ _).trans (add_le_add t1 t2))
    ((abs_add_le _ _).trans (add_le_add t3 t4))).trans (le_of_eq ?_)
  ring

/-- The conditional mutual information of the slice with weights `c e` on Eve's symbols. -/
theorem point_bound (c : Fin 3 → ℝ) (hc : ∀ e, 0 ≤ c e) :
    (9 * c 2 - 2 * ((c 0 + c 2) + (c 1 + c 2))) / 10 ^ 9 ≤
      condMutualInfo (fun s t (_ : Fin 1) => ∑ e, Pv s t e * c e) := by
  unfold condMutualInfo
  simp only [Fin.sum_univ_two, Fin.sum_univ_one, SourceAux.q00 c, SourceAux.q01 c,
    SourceAux.q10 c, SourceAux.q11 c]
  exact IntrinsicAux.out_bound (hc 2) (by linarith [hc 0]) (by linarith [hc 1])

instance slice_finite {x y z : ℕ} (C : GenChannel.{u} z) (P : Fin x → Fin y → Fin z → ℝ)
    (s : Fin x) (t : Fin y) : IsFiniteMeasure (C.slice P s t) := by
  unfold GenChannel.slice
  infer_instance

instance out_finite {x y z : ℕ} (C : GenChannel.{u} z) (P : Fin x → Fin y → Fin z → ℝ) :
    IsFiniteMeasure (C.out P) := by
  unfold GenChannel.out
  infer_instance

variable (C : GenChannel.{u} 3)

/-- The law of the output, written over Eve's symbols. -/
theorem out_apply (A : Set C.Ω) :
    C.out Pv A = ∑ s, ∑ t, ∑ e, ((Pv s t e).toNNReal : ENNReal) * C.κ e A := by
  simp only [GenChannel.out, GenChannel.slice, Fin.sum_univ_two, Fin.sum_univ_three,
    add_apply, Measure.coe_nnreal_smul_apply]

/-- Each output law is absolutely continuous with respect to the law of the output. -/
theorem ac_out (e : Fin 3) : C.κ e ≪ C.out Pv := by
  refine Measure.AbsolutelyContinuous.mk fun A _ hA => ?_
  rw [out_apply] at hA
  obtain ⟨s, t, hst⟩ : ∃ s t : Fin 2, 0 < Pv s t e := by
    fin_cases e
    · exact ⟨0, 0, by simp [Pv]⟩
    · exact ⟨1, 1, by simp [Pv]⟩
    · exact ⟨0, 0, by simp [Pv]⟩
  have h1 := (Finset.sum_eq_zero_iff.1 hA) s (Finset.mem_univ _)
  have h2 := (Finset.sum_eq_zero_iff.1 h1) t (Finset.mem_univ _)
  have h3 := (Finset.sum_eq_zero_iff.1 h2) e (Finset.mem_univ _)
  rcases mul_eq_zero.1 h3 with h | h
  · exfalso
    have : (Pv s t e).toNNReal ≠ 0 := by
      rw [Ne, Real.toNNReal_eq_zero, not_le]
      exact hst
    exact this (by exact_mod_cast h)
  · exact h

/-- The density of a slice is the mixture of the densities of the output laws. -/
theorem density_eq (s t : Fin 2) :
    (C.slice Pv s t).rnDeriv (C.out Pv) =ᵐ[C.out Pv]
      fun w => ∑ e, ((Pv s t e).toNNReal : ENNReal) * (C.κ e).rnDeriv (C.out Pv) w := by
  have hsl : C.slice Pv s t = (Pv s t 0).toNNReal • C.κ 0 + (Pv s t 1).toNNReal • C.κ 1 +
      (Pv s t 2).toNNReal • C.κ 2 := by
    simp only [GenChannel.slice, Fin.sum_univ_three]
  rw [hsl]
  have e1 := Measure.rnDeriv_add' ((Pv s t 0).toNNReal • C.κ 0 + (Pv s t 1).toNNReal • C.κ 1)
    ((Pv s t 2).toNNReal • C.κ 2) (C.out Pv)
  have e2 := Measure.rnDeriv_add' ((Pv s t 0).toNNReal • C.κ 0)
    ((Pv s t 1).toNNReal • C.κ 1) (C.out Pv)
  have s0 := Measure.rnDeriv_smul_left' (C.κ 0) (C.out Pv) (Pv s t 0).toNNReal
  have s1 := Measure.rnDeriv_smul_left' (C.κ 1) (C.out Pv) (Pv s t 1).toNNReal
  have s2 := Measure.rnDeriv_smul_left' (C.κ 2) (C.out Pv) (Pv s t 2).toNNReal
  filter_upwards [e1, e2, s0, s1, s2] with w h1 h2 h0' h1' h2'
  rw [h1, Pi.add_apply, h2, Pi.add_apply, h0', h1', h2', Fin.sum_univ_three]
  simp only [Pi.smul_apply, ENNReal.smul_def, smul_eq_mul]

/-- The real density of a slice. -/
theorem density_real (s t : Fin 2) :
    ∀ᵐ w ∂C.out Pv, ((C.slice Pv s t).rnDeriv (C.out Pv) w).toReal =
      ∑ e, Pv s t e * ((C.κ e).rnDeriv (C.out Pv) w).toReal := by
  have f0 := Measure.rnDeriv_lt_top (C.κ 0) (C.out Pv)
  have f1 := Measure.rnDeriv_lt_top (C.κ 1) (C.out Pv)
  have f2 := Measure.rnDeriv_lt_top (C.κ 2) (C.out Pv)
  filter_upwards [density_eq C s t, f0, f1, f2] with w h hw0 hw1 hw2
  rw [h, Fin.sum_univ_three, Fin.sum_univ_three]
  have hP : ∀ e, ((Pv s t e).toNNReal : ℝ) = Pv s t e :=
    fun e => Real.coe_toNNReal _ (Pv_nonneg s t e)
  rw [ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_add (by finiteness) (by finiteness)]
  simp only [ENNReal.toReal_mul, ENNReal.coe_toReal, hP]

end IntrinsicGenAux

open IntrinsicGenAux

/-- Every channel to a measurable space leaves at least `10⁻⁹` nats of `I(X;Y|Z̄)`. -/
theorem condMutualInfoGen_ge (C : GenChannel.{u} 3) : 1 / 10 ^ 9 ≤ condMutualInfoGen Pv C := by
  set m := C.out Pv with hm
  set G : Fin 3 → C.Ω → ℝ := fun e w => ((C.κ e).rnDeriv m w).toReal with hG
  set d : Fin 2 → Fin 2 → C.Ω → ℝ := fun s t w => ((C.slice Pv s t).rnDeriv m w).toReal with hd
  have hG0 : ∀ e w, 0 ≤ G e w := fun _ _ => ENNReal.toReal_nonneg
  have hGi : ∀ e, Integrable (G e) m := fun e => Measure.integrable_toReal_rnDeriv
  have hG1 : ∀ e, ∫ w, G e w ∂m = 1 := fun e => by
    show ∫ w, ((C.κ e).rnDeriv (C.out Pv) w).toReal ∂(C.out Pv) = 1
    rw [Measure.integral_toReal_rnDeriv (ac_out C e), probReal_univ]
  have hdi : ∀ s t, Integrable (d s t) m := fun s t => Measure.integrable_toReal_rnDeriv
  -- the integrand
  set f : C.Ω → ℝ := fun w => condMutualInfo (fun s t (_ : Fin 1) => d s t w) with hf
  have hfm : Measurable f := by
    have hdm : ∀ s t, Measurable (d s t) := fun s t =>
      (Measure.measurable_rnDeriv _ _).ennreal_toReal
    simp only [hf, condMutualInfo]
    refine Finset.measurable_sum _ fun s _ => Finset.measurable_sum _ fun t _ =>
      Finset.measurable_sum _ fun w _ => ?_
    refine (hdm s t).mul (Measurable.log ?_)
    refine ((hdm s t).mul (Finset.measurable_sum _ fun s' _ => Finset.measurable_sum _
      fun t' _ => hdm s' t')).div ((Finset.measurable_sum _ fun t' _ => hdm s t').mul
        (Finset.measurable_sum _ fun s' _ => hdm s' t))
  have hfi : Integrable f m := by
    refine Integrable.mono' (g := fun w => 4 * ∑ s, ∑ t, d s t w) ?_ hfm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun w => ?_)
    · exact (integrable_finsetSum _ fun s _ => integrable_finsetSum _ fun t _ =>
        hdi s t).const_mul 4
    · rw [Real.norm_eq_abs]
      exact cmi_abs (fun s t _ => d s t w) fun _ _ _ => ENNReal.toReal_nonneg
  -- the lower bound
  set b : C.Ω → ℝ := fun w => (9 * G 2 w - 2 * ((G 0 w + G 2 w) + (G 1 w + G 2 w))) / 10 ^ 9
    with hb
  have i1 : Integrable (fun w => 9 * G 2 w) m := (hGi 2).const_mul 9
  have i3 : Integrable (fun w => G 0 w + G 2 w) m := (hGi 0).add (hGi 2)
  have i4 : Integrable (fun w => G 1 w + G 2 w) m := (hGi 1).add (hGi 2)
  have i2 : Integrable (fun w => 2 * ((G 0 w + G 2 w) + (G 1 w + G 2 w))) m :=
    (i3.add i4).const_mul 2
  have hbi : Integrable b m := (i1.sub i2).div_const _
  have hbf : b ≤ᵐ[m] f := by
    filter_upwards [density_real C 0 0, density_real C 0 1, density_real C 1 0,
      density_real C 1 1] with w h00 h01 h10 h11
    have hpt := point_bound (fun e => G e w) fun e => hG0 e w
    have hfeq : f w = condMutualInfo (fun s t (_ : Fin 1) => ∑ e, Pv s t e * G e w) := by
      simp only [hf]
      congr 1
      funext s t _
      fin_cases s <;> fin_cases t
      · exact h00
      · exact h01
      · exact h10
      · exact h11
    rw [hfeq]
    exact hpt
  have hint : ∫ w, b w ∂m = 1 / 10 ^ 9 := by
    simp only [hb]
    rw [integral_div, integral_sub i1 i2, integral_const_mul, integral_const_mul,
      integral_add i3 i4, integral_add (hGi 0) (hGi 2), integral_add (hGi 1) (hGi 2),
      hG1, hG1, hG1]
    norm_num
  rw [← hint]
  exact integral_mono_ae hbi hfi hbf

/-- `Pv` has positive intrinsic information over channels to arbitrary measurable spaces. -/
theorem intrinsicInfoGen_pos : 0 < intrinsicInfoGen.{u} Pv := by
  have : Nonempty (GenChannel.{u} 3) :=
    ⟨{ Ω := PUnit.{u + 1}, κ := fun _ => Measure.dirac PUnit.unit }⟩
  refine lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 10 ^ 9) (le_ciInf fun C => ?_)
  exact condMutualInfoGen_ge C

end E18
