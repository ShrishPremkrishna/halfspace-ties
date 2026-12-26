import Half.CaseA
import Half.Moments

/-! # A regular list of cosines against the normal density: the error is of the order of the fourth powers -/

namespace Halfspace

open Real Finset MeasureTheory Filter

variable {n : ℕ}

/-- One coordinate, far from zero. -/
lemma tail_one {α : ℝ} (hα : α ≠ 0) :
    ∫ t in Set.Ioi (1 / |α|), exp (-(1 / 2) * dpi (t * α) ^ 2 / α ^ 2) / t ^ 2 ≤ 3 * √(2 * π) * α ^ 2 := by
  have hα' : 0 < |α| := abs_pos.2 hα
  have hd := continuous_dpi
  have h := int_div_sq_le (g := fun t => exp (-(1 / 2) * dpi (t * α) ^ 2 / α ^ 2)) (K := √(π / (1 / 2))) (b := |α|) (T := 1 / |α|)
    (by fun_prop) (fun t => ?_) (by positivity) (sqrt_nonneg _) hα'.le fun l hl => int_dpi hα (by norm_num) _ hl
  · refine h.trans (le_of_eq ?_)
    rw [show π / (1 / 2) = 2 * π by ring, ← sq_abs α]; field_simp; ring
  · rw [abs_of_pos (exp_pos _), exp_le_one_iff]
    have : 0 ≤ dpi (t * α) ^ 2 / α ^ 2 := by positivity
    calc _ = -(1 / 2) * (dpi (t * α) ^ 2 / α ^ 2) := by ring
      _ ≤ 0 := by linarith

/-- The product of the cosines, far from zero. -/
lemma tail_all (a : Fin n → ℝ) (ha : ∑ i, a i ^ 2 = 1) {δ : ℝ} (hδ : 0 < δ) :
    ∫ t in Set.Ioi (1 / δ), exp (-(D a t) ^ 2 / 2) / t ^ 2 ≤ (3 * √(2 * π)) * ∑ i, a i ^ 4 + δ ^ 4 * √(π / 2) := by
  have T0 : 0 < 1 / δ := by positivity
  have hdc := continuous_dpi
  have hDc := continuous_D a
  -- the integrable bound for one coordinate
  set u : Fin n → ℝ → ℝ := fun i => (Set.Ioi (1 / |a i|)).indicator fun t => exp (-(1 / 2) * dpi (t * a i) ^ 2 / a i ^ 2) / t ^ 2 with hu
  have e1 : ∀ i t, |exp (-(1 / 2) * dpi (t * a i) ^ 2 / a i ^ 2)| ≤ 1 := fun i t => by
    rw [abs_of_pos (exp_pos _), exp_le_one_iff, mul_div_assoc]
    have : 0 ≤ dpi (t * a i) ^ 2 / a i ^ 2 := by positivity
    linarith
  have u0 : ∀ i t, 0 ≤ u i t := fun i t => Set.indicator_nonneg (fun t _ => by positivity) t
  have ui : ∀ i, a i ≠ 0 → Integrable (u i) := fun i hi =>
    (integrable_indicator_iff measurableSet_Ioi).2 (div_sq_integrable_Ioi (by fun_prop) (e1 i) (by have := abs_pos.2 hi; positivity))
  have ui' : ∀ i, Integrable fun t => a i ^ 2 * u i t := fun i => by
    rcases eq_or_ne (a i) 0 with h | h
    · simp [h]
    · exact (ui i h).const_mul _
  have g2 : IntegrableOn (fun t : ℝ => δ ^ 4 * (t ^ 2 * exp (-t ^ 2 / 2))) (Set.Ioi 0) := (pow_gauss_integrable 2).const_mul _
  have hpt : ∀ t ∈ Set.Ioi (1 / δ), exp (-(D a t) ^ 2 / 2) / t ^ 2 ≤ ∑ i, a i ^ 2 * u i t + δ ^ 4 * (t ^ 2 * exp (-t ^ 2 / 2)) := fun t (ht : 1 / δ < t) => by
    have t0 : 0 < t := T0.trans ht
    have t1 : 1 ≤ (δ * t) ^ 4 := one_le_pow₀ (by rw [div_lt_iff₀ hδ] at ht; linarith)
    have h1 := exp_D_le a ha (1 / 2) t
    have h2 : ∀ i, exp (-(1 / 2) * dpi (t * a i) ^ 2 / a i ^ 2) / t ^ 2 * a i ^ 2 ≤ a i ^ 2 * u i t + a i ^ 2 * (δ ^ 4 * (t ^ 2 * exp (-t ^ 2 / 2))) := fun i => by
      rw [mul_comm, ← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      by_cases h : t ∈ Set.Ioi (1 / |a i|)
      · simp only [hu, Set.indicator_of_mem h]
        have : 0 ≤ δ ^ 4 * (t ^ 2 * exp (-t ^ 2 / 2)) := by positivity
        linarith
      · rcases eq_or_ne (a i) 0 with h0 | h0
        · exact absurd (by simpa [h0] using t0) h
        have h3 : |t * a i| ≤ 1 := by
          have h4 : t ≤ 1 / |a i| := by simpa using h
          rw [abs_mul, abs_of_pos t0]; rwa [le_div_iff₀ (abs_pos.2 h0)] at h4
        simp only [hu, Set.indicator_of_notMem h, zero_add]
        rw [dpi_eq (h3.trans (by linarith [pi_gt_three])), sq_abs, show -(1 / 2) * (t * a i) ^ 2 / a i ^ 2 = -t ^ 2 / 2 by field_simp, div_le_iff₀ (by positivity)]
        calc _ = 1 * exp (-t ^ 2 / 2) := (one_mul _).symm
          _ ≤ (δ * t) ^ 4 * exp (-t ^ 2 / 2) := by gcongr
          _ = _ := by ring
    calc _ = exp (-(1 / 2) * D a t ^ 2) / t ^ 2 := by congr 2; ring
      _ ≤ (∑ i, a i ^ 2 * exp (-(1 / 2) * dpi (t * a i) ^ 2 / a i ^ 2)) / t ^ 2 := by gcongr
      _ = ∑ i, exp (-(1 / 2) * dpi (t * a i) ^ 2 / a i ^ 2) / t ^ 2 * a i ^ 2 := by rw [sum_div]; exact sum_congr rfl fun i _ => by ring
      _ ≤ _ := sum_le_sum fun i _ => h2 i
      _ = _ := by rw [sum_add_distrib, ← sum_mul, ha, one_mul]
  have is : IntegrableOn (fun t => ∑ i, a i ^ 2 * u i t) (Set.Ioi (1 / δ)) := (integrable_finsetSum _ fun i _ => ui' i).integrableOn
  have ig : IntegrableOn (fun t => δ ^ 4 * (t ^ 2 * exp (-t ^ 2 / 2))) (Set.Ioi (1 / δ)) := g2.mono_set (Set.Ioi_subset_Ioi T0.le)
  have il : IntegrableOn (fun t => exp (-(D a t) ^ 2 / 2) / t ^ 2) (Set.Ioi (1 / δ)) :=
    div_sq_integrable_Ioi (by fun_prop) (fun t => by rw [abs_of_pos (exp_pos _), exp_le_one_iff]; nlinarith [sq_nonneg (D a t)]) T0
  refine (setIntegral_mono_on il (is.add ig) measurableSet_Ioi hpt).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add is ig]
  refine add_le_add ?_ ?_
  · rw [integral_finsetSum _ fun i _ => (ui' i).integrableOn, mul_sum]
    refine sum_le_sum fun i _ => ?_
    rcases eq_or_ne (a i) 0 with h | h
    · simp [h]
    rw [integral_const_mul]
    have h3 : ∫ t in Set.Ioi (1 / δ), u i t ≤ ∫ t, u i t := setIntegral_le_integral (ui i h) (Eventually.of_forall (u0 i))
    have h4 : ∫ t, u i t ≤ 3 * √(2 * π) * a i ^ 2 := by
      simp only [hu]; rw [integral_indicator measurableSet_Ioi]; exact tail_one h
    calc _ ≤ a i ^ 2 * (3 * √(2 * π) * a i ^ 2) := by gcongr; exact h3.trans h4
      _ = _ := by ring
  · rw [← sq_gauss_int, ← integral_const_mul]
    exact setIntegral_mono_set g2 (Eventually.of_forall fun t => by positivity) (Eventually.of_forall (Set.Ioi_subset_Ioi T0.le))

/-- The product of the cosines against the normal density. -/
theorem tail_transfer (a : Fin n → ℝ) (ha : ∑ i, a i ^ 2 = 1) :
    IntegrableOn (fun t => |exp (-t ^ 2 / 2) - ∏ i, cos (t * a i)| / t ^ 2) (Set.Ioi 0) ∧
    ∫ t in Set.Ioi 0, |exp (-t ^ 2 / 2) - ∏ i, cos (t * a i)| / t ^ 2 ≤ 12 * ∑ i, a i ^ 4 := by
  obtain ⟨δ, hδ, hd, -, hq, -⟩ := exists_max a ha
  set q := ∑ i, a i ^ 4 with hqd
  have q0 : 0 ≤ q := (by positivity : 0 ≤ δ ^ 4).trans hq
  have T0 : 0 < 1 / δ := by positivity
  have hDc := continuous_D a
  have i0 : IntegrableOn (fun t => |exp (-t ^ 2 / 2) - ∏ i, cos (t * a i)| / t ^ 2) (Set.Ioi 0) := by
    have h : IntegrableOn _ (Set.Ioi (0 : ℝ)) := ((moment_integrable a 0).sub one_sub_gauss_integrable).abs
    refine h.congr_fun (fun t _ => ?_) measurableSet_Ioi
    simp only [Pi.sub_apply, mul_zero, cos_zero, one_mul]
    rw [← sub_div, abs_div, abs_of_nonneg (sq_nonneg t)]; congr 2; ring
  refine ⟨i0, ?_⟩
  have g2 := (pow_gauss_integrable 2).const_mul (q / 6 + δ ^ 4)
  have il : IntegrableOn (fun t => exp (-(D a t) ^ 2 / 2) / t ^ 2) (Set.Ioi (1 / δ)) :=
    div_sq_integrable_Ioi (by fun_prop) (fun t => by rw [abs_of_pos (exp_pos _), exp_le_one_iff]; nlinarith [sq_nonneg (D a t)]) T0
  have il' : IntegrableOn ((Set.Ioi (1 / δ)).indicator fun t => exp (-(D a t) ^ 2 / 2) / t ^ 2) (Set.Ioi 0) :=
    ((integrable_indicator_iff measurableSet_Ioi).2 il).integrableOn
  have hpt : ∀ t ∈ Set.Ioi (0 : ℝ), |exp (-t ^ 2 / 2) - ∏ i, cos (t * a i)| / t ^ 2 ≤
      (q / 6 + δ ^ 4) * (t ^ 2 * exp (-t ^ 2 / 2)) + (Set.Ioi (1 / δ)).indicator (fun t => exp (-(D a t) ^ 2 / 2) / t ^ 2) t := fun t (ht : 0 < t) => by
    have hG := exp_pos (-t ^ 2 / 2)
    by_cases h : t ∈ Set.Ioi (1 / δ)
    · rw [Set.indicator_of_mem h]
      have h' : 1 / δ < t := h
      have t1 : 1 ≤ (δ * t) ^ 4 := one_le_pow₀ (by rw [div_lt_iff₀ hδ] at h'; linarith)
      have h1 : |exp (-t ^ 2 / 2) - ∏ i, cos (t * a i)| ≤ (q / 6 + δ ^ 4) * (t ^ 4 * exp (-t ^ 2 / 2)) + exp (-(D a t) ^ 2 / 2) := by
        refine (abs_sub _ _).trans (add_le_add ?_ (abs_prod_cos_le a t))
        rw [abs_of_pos hG]
        have h2 : 0 ≤ q / 6 * (t ^ 4 * exp (-t ^ 2 / 2)) := by positivity
        have h3 : 1 * exp (-t ^ 2 / 2) ≤ (δ * t) ^ 4 * exp (-t ^ 2 / 2) := by gcongr
        nlinarith
      rw [div_le_iff₀ (by positivity)]
      refine h1.trans (le_of_eq ?_)
      field_simp
    · rw [Set.indicator_of_notMem h, add_zero]
      have h4 : t ≤ 1 / δ := by simpa using h
      have hta : ∀ i, |t * a i| ≤ 1 := fun i => by
        rw [abs_mul, abs_of_pos ht]
        calc _ ≤ 1 / δ * δ := mul_le_mul h4 (hd i) (abs_nonneg _) T0.le
          _ = 1 := by field_simp
      have h6 := near_diff_le a ha rfl hta
      rw [show exp (-(1 / 2) * t ^ 2) = exp (-t ^ 2 / 2) by congr 1; ring, ← hqd] at h6
      rw [abs_sub_comm, div_le_iff₀ (by positivity)]
      refine h6.trans ?_
      have : 0 ≤ δ ^ 4 * (t ^ 4 * exp (-t ^ 2 / 2)) := by positivity
      nlinarith
  refine (setIntegral_mono_on i0 (g2.add il') measurableSet_Ioi hpt).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add g2 il', integral_const_mul, sq_gauss_int, setIntegral_indicator measurableSet_Ioi,
    show Set.Ioi (0 : ℝ) ∩ Set.Ioi (1 / δ) = Set.Ioi (1 / δ) from Set.inter_eq_right.2 fun t ht => T0.trans ht]
  have h1 := tail_all a ha hδ
  have h2 : √(π / 2) ≤ 1.26 := by rw [sqrt_le_left (by norm_num)]; linarith [pi_lt_d2]
  have h3 : √(2 * π) ≤ 2.51 := by rw [sqrt_le_left (by norm_num)]; linarith [pi_lt_d2]
  have h4 := sqrt_nonneg (π / 2)
  have h5 : δ ^ 4 * √(π / 2) ≤ q * 1.26 := mul_le_mul hq h2 h4 q0
  have h6 : q * √(π / 2) ≤ q * 1.26 := by gcongr
  have h7 : q * √(2 * π) ≤ q * 2.51 := by gcongr
  nlinarith

/-- The same for a list on any finite set. -/
theorem tail_transfer' {ι : Type*} (T : Finset ι) (v : ι → ℝ) (hv : ∑ i ∈ T, v i ^ 2 = 1) :
    IntegrableOn (fun t => |exp (-t ^ 2 / 2) - ∏ i ∈ T, cos (t * v i)| / t ^ 2) (Set.Ioi 0) ∧
    ∫ t in Set.Ioi 0, |exp (-t ^ 2 / 2) - ∏ i ∈ T, cos (t * v i)| / t ^ 2 ≤ 12 * ∑ i ∈ T, v i ^ 4 := by
  have e : ∀ g : ι → ℝ, ∑ j, g (T.equivFin.symm j) = ∑ i ∈ T, g i := fun g => by
    rw [Equiv.sum_comp T.equivFin.symm fun i : T => g i, sum_coe_sort T g]
  have e' : ∀ g : ι → ℝ, ∏ j, g (T.equivFin.symm j) = ∏ i ∈ T, g i := fun g => by
    rw [Equiv.prod_comp T.equivFin.symm fun i : T => g i, prod_coe_sort T g]
  have h := tail_transfer (fun j => v (T.equivFin.symm j)) (by rw [e fun i => v i ^ 2, hv])
  have h1 : ∀ t : ℝ, ∏ j, cos (t * v (T.equivFin.symm j)) = ∏ i ∈ T, cos (t * v i) := fun t => e' fun i => cos (t * v i)
  simpa only [h1, e fun i => v i ^ 4] using h

end Halfspace
