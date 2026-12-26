import Half.HeadTrig

/-! # `|cos x| ^ n` against a normal density -/

namespace Halfspace

open Real MeasureTheory Filter Topology

section
variable {n : ℝ}

/-- The folded normal density. -/
noncomputable def foldG (r x : ℝ) : ℝ := ∑' k : ℤ, exp (-(r ^ 2 * (x + k * π) ^ 2 / 2))

lemma gauss_scaled_integrable {r : ℝ} (hr : 0 < r) : Integrable fun x : ℝ => exp (-(r ^ 2 * x ^ 2 / 2)) :=
  (integrable_exp_neg_mul_sq (show 0 < r ^ 2 / 2 by positivity)).congr (Eventually.of_forall fun x => by simp only; congr 1; ring)

lemma gauss_scaled_int {r : ℝ} (hr : 0 < r) : ∫ x : ℝ, exp (-(r ^ 2 * x ^ 2 / 2)) = 2 * (√(π / 2) / r) := by
  have h := integral_gaussian (r ^ 2 / 2)
  rw [show (fun x : ℝ => exp (-(r ^ 2 * x ^ 2 / 2))) = fun x => exp (-(r ^ 2 / 2) * x ^ 2) by funext x; congr 1; ring, h,
    show π / (r ^ 2 / 2) = (2 / r) ^ 2 * (π / 2) by field_simp, sqrt_mul (by positivity), sqrt_sq (by positivity)]
  ring

/-- Folding, for real functions. -/
lemma fold_real {r : ℝ} (hr : 0 < r) {f : ℝ → ℝ} (hf : Continuous f) (f0 : ∀ x, 0 ≤ f x) (f1 : ∀ x, f x ≤ 1) (hp : Function.Periodic f π) :
    IntegrableOn (fun x => f x * foldG r x) (Set.Ioc 0 π) ∧
      ∫ x in Set.Ioc 0 π, f x * foldG r x = ∫ x, f x * exp (-(r ^ 2 * x ^ 2 / 2)) := by
  have hg := gauss_scaled_integrable hr
  have hfg : Integrable fun x => f x * exp (-(r ^ 2 * x ^ 2 / 2)) :=
    hg.bdd_mul (c := 1) hf.aestronglyMeasurable (Eventually.of_forall fun x => by rw [norm_eq_abs, abs_of_nonneg (f0 x)]; exact f1 x)
  have h := lfold_mul (f := fun x => ENNReal.ofReal (f x)) (fun x => by simp only [hp x]) (by fun_prop)
    (g := fun x => ENNReal.ofReal (exp (-(r ^ 2 * x ^ 2 / 2)))) (by fun_prop)
  have e1 : ∀ x, ∑' k : ℤ, ENNReal.ofReal (exp (-(r ^ 2 * (x + k * π) ^ 2 / 2))) = ENNReal.ofReal (foldG r x) := fun x =>
    (ENNReal.ofReal_tsum_of_nonneg (fun k => (exp_pos _).le) (fold_gauss_summable hr x)).symm
  have e2 : ∀ x, 0 ≤ foldG r x := fun x => tsum_nonneg fun k => (exp_pos _).le
  simp only [e1, ← ENNReal.ofReal_mul (f0 _)] at h
  rw [← ofReal_integral_eq_lintegral_ofReal hfg (Eventually.of_forall fun x => mul_nonneg (f0 x) (exp_pos _).le)] at h
  have hm : Measurable fun x => foldG r x := by
    have : (fun x => foldG r x) = fun x => (∑' k : ℤ, ENNReal.ofReal (exp (-(r ^ 2 * (x + k * π) ^ 2 / 2)))).toReal := by
      funext x; rw [e1, ENNReal.toReal_ofReal (e2 x)]
    rw [this]
    exact (Measurable.tsum fun k => by fun_prop).ennreal_toReal
  have hn : ∀ x, 0 ≤ f x * foldG r x := fun x => mul_nonneg (f0 x) (e2 x)
  have hi : IntegrableOn (fun x => f x * foldG r x) (Set.Ioc 0 π) := by
    refine ⟨(hf.measurable.mul hm).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hn), ← h]
    exact ENNReal.ofReal_lt_top
  refine ⟨hi, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hn),
    ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun x => mul_nonneg (f0 x) (exp_pos _).le) (integral_nonneg hn)] at h
  exact h.symm

/-- `|cos x| ^ n` and the folded density decrease together, so that the mean of the product is at least the product of the means. -/
theorem int_cos_gauss (hn : 0 < n) {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1 / 2) :
    pm n * (√(π / 2) / r) ≤ ∫ x in Set.Ioi (0 : ℝ), |cos x| ^ n * exp (-(r ^ 2 * x ^ 2 / 2)) := by
  have hc := cos_rpow_cont hn.le
  obtain ⟨i1, h1⟩ := fold_real hr hc (cos_rpow_nonneg (n := n)) (cos_rpow_le_one hn.le) cos_rpow_periodic
  obtain ⟨i2, h2⟩ := fold_real hr (f := fun _ => 1) continuous_const (fun _ => zero_le_one) (fun _ => le_rfl) fun _ => rfl
  simp only [one_mul] at i2 h2
  rw [gauss_scaled_int hr] at h2
  have h3 := integral_comp_abs (f := fun x => |cos x| ^ n * exp (-(r ^ 2 * x ^ 2 / 2)))
  simp only [cos_abs, sq_abs] at h3
  rw [h3] at h1
  have hp := pm_int (n := n)
  set p := pm n with hpd
  have p0 : 0 ≤ p := pm_nonneg
  have p1 : p ≤ 1 := pm_le_one hn.le
  -- the point where `|cos| ^ n` equals its mean
  set y := arccos (p ^ (1 / n)) with hy
  have hq0 : 0 ≤ p ^ (1 / n) := rpow_nonneg p0 _
  have hcy : cos y = p ^ (1 / n) := cos_arccos (by linarith) (rpow_le_one p0 p1 (by positivity))
  have hyp : |cos y| ^ n = p := by
    rw [hcy, abs_of_nonneg hq0, ← rpow_mul p0, one_div_mul_cancel hn.ne', rpow_one]
  have hpt : ∀ x, 0 ≤ (|cos x| ^ n - p) * (foldG r x - foldG r y) := fun x => by
    rcases le_total |cos x| |cos y| with h | h
    · refine mul_nonneg_of_nonpos_of_nonpos ?_ (sub_nonpos.2 (fold_gauss_mono hr hr' ?_))
      · rw [← hyp, sub_nonpos]; exact rpow_le_rpow (abs_nonneg _) h hn.le
      · rw [cos_two_mul, cos_two_mul]; have := sq_le_sq.2 h; linarith
    · refine mul_nonneg ?_ (sub_nonneg.2 (fold_gauss_mono hr hr' ?_))
      · rw [← hyp, sub_nonneg]; exact rpow_le_rpow (abs_nonneg _) h hn.le
      · rw [cos_two_mul, cos_two_mul]; have := sq_le_sq.2 h; linarith
  have key := integral_nonneg (μ := volume.restrict (Set.Ioc 0 π)) hpt
  have ic : IntegrableOn (fun x => |cos x| ^ n) (Set.Ioc 0 π) := hc.integrableOn_Ioc
  have e : ∀ x, (|cos x| ^ n - p) * (foldG r x - foldG r y) = (|cos x| ^ n * foldG r x - p * foldG r x) - (foldG r y * |cos x| ^ n - p * foldG r y) := fun x => by ring
  simp only [e] at key
  have ik : IntegrableOn (fun _ : ℝ => p * foldG r y) (Set.Ioc 0 π) := integrableOn_const (by simp)
  have i3 : IntegrableOn (fun x => p * foldG r x) (Set.Ioc 0 π) := i2.const_mul p
  have i4 : IntegrableOn (fun x => foldG r y * |cos x| ^ n) (Set.Ioc 0 π) := ic.const_mul _
  have i5 : IntegrableOn (fun x => |cos x| ^ n * foldG r x - p * foldG r x) (Set.Ioc 0 π) := i1.sub i3
  have i6 : IntegrableOn (fun x => foldG r y * |cos x| ^ n - p * foldG r y) (Set.Ioc 0 π) := i4.sub ik
  rw [integral_sub i5 i6, integral_sub i1 i3, integral_sub i4 ik,
    integral_const_mul, integral_const_mul, hp, h1, h2, setIntegral_const, volume_real_Ioc_of_le pi_pos.le, smul_eq_mul] at key
  linarith

/-- The effect of the smoothing. -/
lemma int_cos_smooth (hn : 0 < n) :
    IntegrableOn (fun x => |cos x| ^ n * ((1 - exp (-(x ^ 2 / 8))) / x ^ 2)) (Set.Ioi 0) ∧
      pm n * (√(π / 2) / 2) ≤ ∫ x in Set.Ioi (0 : ℝ), |cos x| ^ n * ((1 - exp (-(x ^ 2 / 8))) / x ^ 2) := by
  have hc := cos_rpow_cont hn.le
  have b : ∀ x : ℝ, 0 ≤ 1 - exp (-(x ^ 2 / 8)) ∧ 1 - exp (-(x ^ 2 / 8)) ≤ x ^ 2 ∧ 1 - exp (-(x ^ 2 / 8)) ≤ 1 := fun x => by
    have h1 := add_one_le_exp (-(x ^ 2 / 8))
    have h2 : exp (-(x ^ 2 / 8)) ≤ 1 := exp_le_one_iff.2 (by nlinarith [sq_nonneg x])
    exact ⟨by linarith, by nlinarith [sq_nonneg x], by linarith [exp_pos (-(x ^ 2 / 8))]⟩
  have hi : IntegrableOn (fun x => |cos x| ^ n * ((1 - exp (-(x ^ 2 / 8))) / x ^ 2)) (Set.Ioi 0) := by
    have := div_sq_integrable (g := fun x => |cos x| ^ n * (1 - exp (-(x ^ 2 / 8)))) (C := 1) (by fun_prop) (fun x => ?_) fun x => ?_
    · simpa only [mul_div_assoc] using this
    all_goals
      obtain ⟨h1, h2, h3⟩ := b x
      have c0 := cos_rpow_nonneg (n := n) x
      have c1 := cos_rpow_le_one hn.le x
      rw [abs_of_nonneg (mul_nonneg c0 h1)]
      nlinarith
  refine ⟨hi, ?_⟩
  have hin : ∀ x ∈ Set.Ioi (0 : ℝ), ENNReal.ofReal ((1 - exp (-(x ^ 2 / 8))) / x ^ 2) = ∫⁻ r in Set.Ioc (0 : ℝ) (1 / 2), ENNReal.ofReal (r * exp (-(r ^ 2 * x ^ 2 / 2))) := fun x (hx : 0 < x) => by
    have hcont : Continuous fun r : ℝ => r * exp (-(r ^ 2 * x ^ 2 / 2)) := by fun_prop
    rw [← ofReal_integral_eq_lintegral_ofReal hcont.integrableOn_Ioc
      ((ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun r hr => mul_nonneg hr.1.le (exp_pos _).le)),
      ← intervalIntegral.integral_of_le (by norm_num)]
    congr 1
    have hd : ∀ r ∈ Set.uIcc (0 : ℝ) (1 / 2), HasDerivAt (fun r : ℝ => -(exp (-(r ^ 2 * x ^ 2 / 2)) / x ^ 2)) (r * exp (-(r ^ 2 * x ^ 2 / 2))) r := fun r _ => by
      have h := (((((hasDerivAt_pow 2 r).mul_const (x ^ 2)).div_const 2).neg).exp.div_const (x ^ 2)).neg
      refine h.congr_deriv ?_
      simp; field_simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable _ _)]
    rw [show -((1 / 2 : ℝ) ^ 2 * x ^ 2 / 2) = -(x ^ 2 / 8) by ring]
    simp; ring
  have h1 : ∀ x ∈ Set.Ioi (0 : ℝ), 0 ≤ |cos x| ^ n * ((1 - exp (-(x ^ 2 / 8))) / x ^ 2) := fun x _ =>
    mul_nonneg (cos_rpow_nonneg x) (div_nonneg (b x).1 (sq_nonneg _))
  rw [← ENNReal.ofReal_le_ofReal_iff (setIntegral_nonneg measurableSet_Ioi h1), ofReal_integral_eq_lintegral_ofReal hi
    ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall h1))]
  calc _ = ∫⁻ r in Set.Ioc (0 : ℝ) (1 / 2), ENNReal.ofReal (pm n * √(π / 2)) := by
        rw [setLIntegral_const, volume_Ioc, ← ENNReal.ofReal_mul (mul_nonneg pm_nonneg (sqrt_nonneg _))]; congr 1; ring
    _ ≤ ∫⁻ r in Set.Ioc (0 : ℝ) (1 / 2), ∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (|cos x| ^ n * (r * exp (-(r ^ 2 * x ^ 2 / 2)))) := by
        refine setLIntegral_mono' measurableSet_Ioc fun r hr => ?_
        have h2 := int_cos_gauss hn hr.1 hr.2
        have h3 : Integrable fun x => |cos x| ^ n * exp (-(r ^ 2 * x ^ 2 / 2)) :=
          (gauss_scaled_integrable hr.1).bdd_mul (c := 1) hc.aestronglyMeasurable
            (Eventually.of_forall fun x => by rw [norm_eq_abs, abs_of_nonneg (cos_rpow_nonneg x)]; exact cos_rpow_le_one hn.le x)
        have h4 : ∀ x, |cos x| ^ n * (r * exp (-(r ^ 2 * x ^ 2 / 2))) = r * (|cos x| ^ n * exp (-(r ^ 2 * x ^ 2 / 2))) := fun x => by ring
        simp only [h4]
        rw [← ofReal_integral_eq_lintegral_ofReal (h3.integrableOn.const_mul r)
          (Eventually.of_forall fun x => mul_nonneg hr.1.le (mul_nonneg (cos_rpow_nonneg x) (exp_pos _).le)), integral_const_mul]
        refine ENNReal.ofReal_le_ofReal ?_
        have h5 := mul_le_mul_of_nonneg_left h2 hr.1.le
        have h6 : r * (pm n * (√(π / 2) / r)) = pm n * √(π / 2) := by have := hr.1.ne'; field_simp
        rwa [h6] at h5
    _ = ∫⁻ x in Set.Ioi (0 : ℝ), ∫⁻ r in Set.Ioc (0 : ℝ) (1 / 2), ENNReal.ofReal (|cos x| ^ n * (r * exp (-(r ^ 2 * x ^ 2 / 2)))) := by
        refine lintegral_lintegral_swap (Measurable.aemeasurable ?_)
        have := hc.measurable
        unfold Function.uncurry; fun_prop
    _ = _ := by
        refine setLIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
        simp only [ENNReal.ofReal_mul (cos_rpow_nonneg (n := n) _)]
        rw [lintegral_const_mul _ (by fun_prop), hin x hx]

/-- The smoothed integral. -/
theorem int_smooth (hn : 1 < n) :
    IntegrableOn (fun x => (1 - exp (-(x ^ 2 / 8)) * |cos x| ^ n) / x ^ 2) (Set.Ioi 0) ∧
      (n + k0 / 2) * pm n ≤ (2 / π) * ∫ x in Set.Ioi (0 : ℝ), (1 - exp (-(x ^ 2 / 8)) * |cos x| ^ n) / x ^ 2 := by
  have hn0 : 0 < n := by linarith
  have a1 := one_sub_cos_rpow_integrable hn.le
  have a2 := int_cos_rpow hn
  obtain ⟨b1, b2⟩ := int_cos_smooth hn0
  have e : ∀ x : ℝ, (1 - exp (-(x ^ 2 / 8)) * |cos x| ^ n) / x ^ 2 = (1 - |cos x| ^ n) / x ^ 2 + |cos x| ^ n * ((1 - exp (-(x ^ 2 / 8))) / x ^ 2) := fun x => by ring
  simp only [e]
  refine ⟨a1.add b1, ?_⟩
  rw [integral_add a1 b1, mul_add, add_mul]
  refine add_le_add a2 ?_
  have hk : (2 / π) * √(π / 2) = k0 := by rw [k0_eq_int, one_sub_gauss_int]
  have h2 := mul_le_mul_of_nonneg_left b2 (show 0 ≤ 2 / π by positivity)
  refine le_trans (le_of_eq ?_) h2
  rw [← hk]; ring

end

end Halfspace
