import Half.HeadFold
import Half.HeadTheta
import Half.Tail
import Mathlib.Analysis.InnerProductSpace.NormPow

/-! # The means of `|cos x| ^ n`, `n` real, and the smoothed integral -/

namespace Halfspace

open Real MeasureTheory Filter Topology

/-- The mean of `|cos x| ^ n`. -/
noncomputable def pm (n : ℝ) : ℝ := (1 / π) * ∫ x in (0 : ℝ)..π, |cos x| ^ n

section
variable {n : ℝ}

lemma cos_rpow_cont (hn : 0 ≤ n) : Continuous fun x => |cos x| ^ n := by
  exact continuous_cos.abs.rpow_const fun _ => Or.inr hn

lemma cos_rpow_nonneg (x : ℝ) : 0 ≤ |cos x| ^ n := rpow_nonneg (abs_nonneg _) _

lemma cos_rpow_le_one (hn : 0 ≤ n) (x : ℝ) : |cos x| ^ n ≤ 1 := rpow_le_one (abs_nonneg _) (abs_cos_le_one x) hn

lemma cos_rpow_periodic : Function.Periodic (fun x => |cos x| ^ n) π := fun x => by simp only [cos_add_pi, abs_neg]

lemma pm_int : ∫ x in Set.Ioc 0 π, |cos x| ^ n = π * pm n := by
  rw [pm, intervalIntegral.integral_of_le pi_pos.le]; field_simp

lemma pm_nonneg : 0 ≤ pm n := mul_nonneg (by positivity) (intervalIntegral.integral_nonneg pi_pos.le fun _ _ => cos_rpow_nonneg _)

lemma pm_anti {m n : ℝ} (hm : 0 < m) (h : m ≤ n) : pm n ≤ pm m := by
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine intervalIntegral.integral_mono_on pi_pos.le ((cos_rpow_cont (hm.le.trans h)).intervalIntegrable _ _) ((cos_rpow_cont hm.le).intervalIntegrable _ _) fun x _ => ?_
  rcases (abs_nonneg (cos x)).eq_or_lt with h0 | h0
  · rw [← h0, zero_rpow hm.ne', zero_rpow (hm.trans_le h).ne']
  · exact rpow_le_rpow_of_exponent_ge h0 (abs_cos_le_one x) h

lemma pm_le_one (hn : 0 ≤ n) : pm n ≤ 1 := by
  have : ∫ x in (0 : ℝ)..π, |cos x| ^ n ≤ ∫ x in (0 : ℝ)..π, (1 : ℝ) :=
    intervalIntegral.integral_mono_on pi_pos.le ((cos_rpow_cont hn).intervalIntegrable _ _) (by simp) fun x _ => cos_rpow_le_one hn x
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at this
  calc _ ≤ 1 / π * π := by unfold pm; gcongr
    _ = 1 := by field_simp

/-- `1 - |cos x| ^ n ≤ n sin² x` for `n ≥ 1`. -/
lemma one_sub_cos_rpow_le (hn : 1 ≤ n) (x : ℝ) : 1 - |cos x| ^ n ≤ n * sin x ^ 2 := by
  have h1 : |cos x| ^ (2 * n) ≤ |cos x| ^ n := by
    rcases (abs_nonneg (cos x)).eq_or_lt with h0 | h0
    · rw [← h0, zero_rpow (by linarith), zero_rpow (by linarith)]
    · exact rpow_le_rpow_of_exponent_ge h0 (abs_cos_le_one x) (by linarith)
  have h2 : 1 + n * (-(sin x ^ 2)) ≤ (1 + -(sin x ^ 2)) ^ n := one_add_mul_self_le_rpow_one_add (by nlinarith [sin_sq_le_one x]) hn
  have h3 : (1 + -(sin x ^ 2)) ^ n = |cos x| ^ (2 * n) := by
    rw [rpow_mul (abs_nonneg _), rpow_two, sq_abs, cos_sq']; congr 1
  rw [h3] at h2; linarith

lemma one_sub_cos_rpow_integrable (hn : 1 ≤ n) : IntegrableOn (fun x => (1 - |cos x| ^ n) / x ^ 2) (Set.Ioi 0) := by
  have := cos_rpow_cont (n := n) (by linarith)
  refine div_sq_integrable (C := n) (by fun_prop) (fun x => ?_) fun x => ?_ <;>
    rw [abs_of_nonneg (by linarith [cos_rpow_le_one (n := n) (by linarith) x])]
  · linarith [cos_rpow_nonneg (n := n) x]
  · refine (one_sub_cos_rpow_le hn x).trans ?_
    have : sin x ^ 2 ≤ x ^ 2 := by rw [← sq_abs, ← sq_abs x]; have := abs_sin_le_abs (x := x); gcongr
    gcongr

lemma hasDerivAt_cos_rpow (hn : 1 < n) (x : ℝ) : HasDerivAt (fun x => |cos x| ^ n) (-(n * |cos x| ^ (n - 2) * cos x * sin x)) x :=
  ((hasDerivAt_abs_rpow (cos x) hn).comp x (hasDerivAt_cos x)).congr_deriv (by ring)

lemma cos_rpow_sub_two (hn : 1 < n) (x : ℝ) : |cos x| ^ (n - 2) * cos x * cos x = |cos x| ^ n := by
  rcases eq_or_ne (cos x) 0 with h | h
  · rw [h, abs_zero, zero_rpow (by linarith : n ≠ 0)]; ring
  · have h0 : 0 < |cos x| := abs_pos.2 h
    rw [mul_assoc, ← sq, ← sq_abs, ← rpow_two, ← rpow_add h0]; congr 1; ring

/-- By parts against the cotangent. -/
lemma int_cos_div_sin (hn : 1 < n) :
    IntegrableOn (fun x => (1 - |cos x| ^ n) / sin x ^ 2) (Set.Ioc 0 π) ∧ ∫ x in Set.Ioc 0 π, (1 - |cos x| ^ n) / sin x ^ 2 = n * (π * pm n) := by
  have hc := cos_rpow_cont (n := n) (by linarith)
  have hs : ∀ x ∈ Set.Ioo 0 π, 0 < sin x := fun x hx => sin_pos_of_pos_of_lt_pi hx.1 hx.2
  have h1 : ∀ x, 0 ≤ 1 - |cos x| ^ n := fun x => by linarith [cos_rpow_le_one (n := n) (by linarith) x]
  have hi : IntegrableOn (fun x => (1 - |cos x| ^ n) / sin x ^ 2) (Set.Ioc 0 π) := by
    refine Integrable.mono' (g := fun _ => n) (integrableOn_const (by simp)) (((continuous_const.sub hc).measurable.div (continuous_sin.pow 2).measurable).aestronglyMeasurable) (Eventually.of_forall fun x => ?_)
    rw [norm_eq_abs, abs_of_nonneg (div_nonneg (h1 x) (sq_nonneg _))]
    exact div_le_of_le_mul₀ (sq_nonneg _) (by linarith) (one_sub_cos_rpow_le hn.le x)
  refine ⟨hi, ?_⟩
  have hd : ∀ x ∈ Set.Ioo 0 π, HasDerivAt (fun x => -(cos x / sin x * (1 - |cos x| ^ n))) ((1 - |cos x| ^ n) / sin x ^ 2 - n * |cos x| ^ n) x := fun x hx => by
    have h := ((((hasDerivAt_cos x).div (hasDerivAt_sin x) (hs x hx).ne').mul ((hasDerivAt_cos_rpow hn x).const_sub 1))).neg
    refine h.congr_deriv ?_
    have h2 := hs x hx
    have h3 := sin_sq_add_cos_sq x
    have h4 := cos_rpow_sub_two hn x
    simp only [Pi.div_apply]
    rw [← h4]
    field_simp
    linear_combination (1 - |cos x| ^ (n - 2) * cos x * cos x) * h3
  have hb : ∀ x ∈ Set.Ioo 0 π, ‖-(cos x / sin x * (1 - |cos x| ^ n))‖ ≤ n * sin x := fun x hx => by
    have h2 := hs x hx
    rw [norm_neg, norm_eq_abs, abs_mul, abs_div, abs_of_pos h2, abs_of_nonneg (h1 x), div_mul_eq_mul_div, div_le_iff₀ h2]
    calc _ ≤ 1 * (n * sin x ^ 2) := mul_le_mul (abs_cos_le_one x) (one_sub_cos_rpow_le hn.le x) (h1 x) zero_le_one
      _ = _ := by ring
  have hl : ∀ y : ℝ, sin y = 0 → ∀ s : Set ℝ, Set.Ioo 0 π ∈ 𝓝[s] y → Tendsto (fun x => -(cos x / sin x * (1 - |cos x| ^ n))) (𝓝[s] y) (𝓝 0) := fun y hy s hs' => by
    refine squeeze_zero_norm' (a := fun x => n * sin x) (by filter_upwards [hs'] with x hx using hb x hx) ?_
    have : Tendsto (fun x => n * sin x) (𝓝 y) (𝓝 (n * sin y)) := (continuous_const.mul continuous_sin).tendsto y
    rw [hy, mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hi' : IntervalIntegrable (fun x => (1 - |cos x| ^ n) / sin x ^ 2) volume 0 π := (intervalIntegrable_iff_integrableOn_Ioc_of_le pi_pos.le).2 hi
  have hj : IntervalIntegrable (fun x => n * |cos x| ^ n) volume 0 π := (continuous_const.mul hc).intervalIntegrable _ _
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto pi_pos hd (hi'.sub hj)
    (hl 0 sin_zero _ (Ioo_mem_nhdsGT pi_pos)) (hl π sin_pi _ (Ioo_mem_nhdsLT pi_pos))
  rw [intervalIntegral.integral_sub hi' hj, intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le pi_pos.le, sub_zero] at h
  rw [pm]; field_simp; linarith

/-- The integral without smoothing. -/
theorem int_cos_rpow (hn : 1 < n) : n * pm n ≤ (2 / π) * ∫ x in Set.Ioi (0 : ℝ), (1 - |cos x| ^ n) / x ^ 2 := by
  have hc := cos_rpow_cont (n := n) (by linarith)
  have h1 : ∀ x, 0 ≤ 1 - |cos x| ^ n := fun x => by linarith [cos_rpow_le_one (n := n) (by linarith) x]
  have hi := one_sub_cos_rpow_integrable hn.le
  set G : ℝ → ℝ := fun x => (1 - |cos x| ^ n) / x ^ 2 with hG
  have e : ∀ x, G |x| = G x := fun x => by simp only [hG, cos_abs, sq_abs]
  have hiR : Integrable G := by
    have h3 : IntegrableOn G (Set.Iic 0) := by
      rw [integrableOn_Iic_iff_integrableOn_Iio]
      have h4 := IntegrableOn.comp_neg_Iio (c := (0 : ℝ)) (f := G) (by rwa [neg_zero])
      exact h4.congr_fun (fun x _ => by simp only [hG, cos_neg, neg_sq]) measurableSet_Iio
    rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
    exact h3.union hi
  have h2 := integral_comp_abs (f := G)
  simp only [e] at h2
  obtain ⟨j1, j2⟩ := int_cos_div_sin hn
  have G0 : ∀ x, 0 ≤ G x := fun x => div_nonneg (h1 x) (sq_nonneg _)
  have key : ENNReal.ofReal (n * (π * pm n)) ≤ ENNReal.ofReal (∫ x, G x) := by
    rw [ofReal_integral_eq_lintegral_ofReal hiR (Eventually.of_forall G0), ← j2,
      ofReal_integral_eq_lintegral_ofReal j1 (Eventually.of_forall fun x => div_nonneg (h1 x) (sq_nonneg _))]
    have e1 : ∀ x, ENNReal.ofReal (G x) = ENNReal.ofReal (1 - |cos x| ^ n) * ENNReal.ofReal (1 / x ^ 2) := fun x => by
      rw [← ENNReal.ofReal_mul (h1 x), mul_one_div]
    simp only [e1]
    rw [lfold_mul (fun x => by rw [cos_add_pi, abs_neg]) (by fun_prop) (by fun_prop)]
    rw [← restrict_Ioo_eq_restrict_Ioc]
    refine setLIntegral_mono' measurableSet_Ioo fun x hx => ?_
    rw [← mul_one_div, ENNReal.ofReal_mul (h1 x)]
    gcongr
    exact inv_sin_sq_le_tsum hx
  rw [ENNReal.ofReal_le_ofReal_iff (integral_nonneg G0), h2] at key
  have := pi_pos
  rw [div_mul_eq_mul_div, le_div_iff₀ this]; linarith

end

end Halfspace
