import Half.Moments

/-! # The jump in the normal Stein equation

Use the Laplace transform of the half Gaussian. Integration by parts
gives the equation. Supporting lines of the integrand bound the secant
directly, including intervals that cross zero.
-/

namespace Halfspace.X
open Real Filter MeasureTheory
noncomputable section

def a : ℝ := k0 / 2
def kernel (t u : ℝ) : ℝ := exp (-t * u - (1 / 2) * u ^ 2)
def tailF (t : ℝ) : ℝ := a * ∫ u in Set.Ioi 0, kernel t u
def tailJ (t : ℝ) : ℝ := t * tailF t - a

lemma a_bounds : 0.398 < a ∧ a < 0.4 := by
  have h := k0_sq
  have h₁ : 0.796 ^ 2 < 2 / π := by rw [lt_div_iff₀ pi_pos]; linarith [pi_lt_d2]
  have h₂ : 2 / π < 0.8 ^ 2 := by rw [div_lt_iff₀ pi_pos]; linarith [pi_gt_d2]
  dsimp [a]; constructor <;> nlinarith [k0_pos]

lemma apos : 0 < a := half_pos k0_pos

lemma tailF_zero : tailF 0 = 1 / 2 := by
  have h := gm0 (show (0 : ℝ) < 1 by norm_num)
  simp only [sqrt_one, one_mul] at h
  have he : kernel 0 = fun u : ℝ => exp (-(1/2)*u^2) := by funext u; unfold kernel; congr 1; ring
  rw [tailF, he, h, a, k0, div_mul_eq_mul_div, ← sqrt_mul (by positivity), show 2 / π * (π / 2) = 1 by field_simp, sqrt_one]

lemma kernel_bound {x y u : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : 0 ≤ u) :
    |kernel x u - kernel y u| ≤ |x-y| * (u * kernel 0 u) := by
  have h (s t : ℝ) (hs : 0 ≤ s) : kernel s u - kernel t u ≤ |s-t| * (u * kernel 0 u) := by
    have h' : (1 + (s-t)*u) * kernel s u ≤ kernel t u := by
      rw [kernel, kernel, ← show (s-t)*u + (-s*u - 1/2*u^2) = -t*u - 1/2*u^2 by ring, exp_add]
      exact mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp ((s-t)*u)]) (exp_pos _).le
    have hp : 0 ≤ kernel s u := (exp_pos _).le
    have hb : kernel s u ≤ kernel 0 u := exp_le_exp.mpr (by nlinarith)
    calc _ ≤ (t-s) * u * kernel s u := by linarith
      _ ≤ |s-t| * u * kernel 0 u := by gcongr; linarith [neg_abs_le (s-t)]
      _ = _ := by ring
  exact abs_sub_le_iff.mpr ⟨h x y hx, by simpa [abs_sub_comm y x] using h y x hy⟩

lemma kernel_int {t : ℝ} (ht : 0 ≤ t) (m : ℕ) :
    IntegrableOn (fun u : ℝ => u ^ m * kernel t u) (Set.Ioi 0) := by
  refine Integrable.mono' (gm_int (show (0 : ℝ) < 1 by norm_num) m)
    (Measurable.aestronglyMeasurable (by unfold kernel; fun_prop)) ?_
  filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with u (hu : 0 < u)
  rw [norm_eq_abs, kernel, abs_of_pos (by positivity)]
  gcongr; nlinarith

lemma ki0 {t : ℝ} (ht : 0 ≤ t) : IntegrableOn (kernel t) (Set.Ioi 0) := by simpa using kernel_int ht 0
lemma ki1 {t : ℝ} (ht : 0 ≤ t) : IntegrableOn (fun u => u * kernel t u) (Set.Ioi 0) := by simpa using kernel_int ht 1

lemma tailJ_eq {t : ℝ} (ht : 0 ≤ t) : tailJ t = -a * ∫ u in Set.Ioi 0, u * kernel t u := by
  have hd (u : ℝ) : HasDerivAt (kernel t) (-(t * kernel t u + u * kernel t u)) u := by
    have h := (((hasDerivAt_id' u).const_mul (-t)).sub ((hasDerivAt_pow 2 u).const_mul (1/2))).exp
    refine h.congr_deriv ?_
    unfold kernel; norm_num; ring
  have h1 := (ki0 ht).const_mul t
  have h2 := ki1 ht
  have h3 := (h1.add h2).neg
  have hl := tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (a := 0) (fun u _ => hd u) h3 (ki0 ht)
  have h := integral_Ioi_of_hasDerivAt_of_tendsto (hd 0).continuousAt.continuousWithinAt (fun u _ => hd u) h3 hl
  simp only [integral_neg, integral_add h1 h2, integral_const_mul,
    show kernel t 0 = 1 by simp [kernel]] at h
  unfold tailJ tailF
  linear_combination -a * h

lemma tailJ_lip {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |tailJ x - tailJ y| ≤ |x-y| := by
  have h2 : a * (∫ u in Set.Ioi 0, u ^ 2 * kernel 0 u) = 1/2 := by
    have h := gm2 (show (0:ℝ) < 1 by norm_num)
    rw [sqrt_one, one_mul, div_one, ← gm0 (show (0:ℝ) < 1 by norm_num), sqrt_one, one_mul] at h
    have he : kernel 0 = fun u : ℝ => exp (-(1/2)*u^2) := by funext u; unfold kernel; congr 1; ring
    rw [he, h, ← he]; exact tailF_zero
  rw [tailJ_eq hx, tailJ_eq hy, ← mul_sub, ← integral_sub (ki1 hx) (ki1 hy), abs_mul, abs_neg, abs_of_pos apos]
  have ht : |∫ u in Set.Ioi 0, u * kernel x u - u * kernel y u| ≤
      |x-y| * ∫ u in Set.Ioi 0, u ^ 2 * kernel 0 u := by
    rw [← integral_const_mul, ← norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans (setIntegral_mono_on ((ki1 hx).sub (ki1 hy)).norm
      ((kernel_int le_rfl 2).const_mul _) measurableSet_Ioi fun u (hu : 0 < u) => ?_)
    rw [norm_eq_abs, ← mul_sub, abs_mul, abs_of_pos hu]
    exact (mul_le_mul_of_nonneg_left (kernel_bound hx hy hu.le) hu.le).trans (le_of_eq (by ring))
  refine (mul_le_mul_of_nonneg_left ht apos.le).trans ?_
  rw [mul_left_comm, h2]; linarith [abs_nonneg (x-y)]

lemma tail_support {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    tailJ y * (x-y) ≤ tailF x - tailF y := by
  have h : (y-x) * (∫ u in Set.Ioi 0, u * kernel y u) ≤
      (∫ u in Set.Ioi 0, kernel x u) - ∫ u in Set.Ioi 0, kernel y u := by
    rw [← integral_const_mul, ← integral_sub (ki0 hx) (ki0 hy)]
    refine setIntegral_mono_on ((ki1 hy).const_mul _) ((ki0 hx).sub (ki0 hy)) measurableSet_Ioi fun u _ => ?_
    have he : exp ((y-x)*u) * kernel y u = kernel x u := by
      unfold kernel; rw [← exp_add]; congr 1; ring
    linarith [mul_le_mul_of_nonneg_right (add_one_le_exp ((y-x)*u)) (show 0 ≤ kernel y u from (exp_pos _).le)]
  rw [tailJ_eq hy, tailF, tailF]
  linarith [mul_le_mul_of_nonneg_left h apos.le]

lemma tailF_bounds {t : ℝ} (ht : 0 ≤ t) : 0 ≤ tailF t ∧ tailF t ≤ 1/2 := by
  have hn : tailJ t ≤ 0 := by
    rw [tailJ_eq ht]
    refine mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr apos.le) (setIntegral_nonneg measurableSet_Ioi ?_)
    intro u hu
    exact mul_nonneg (le_of_lt hu) (exp_pos _).le
  refine ⟨mul_nonneg apos.le (setIntegral_nonneg measurableSet_Ioi fun u _ => (exp_pos _).le), ?_⟩
  linarith [tail_support (x := 0) le_rfl ht, tailF_zero, mul_nonpos_of_nonpos_of_nonneg hn ht]

def F (x : ℝ) : ℝ := if 0 ≤ x then tailF x else -tailF (-x)
def J (x : ℝ) : ℝ := x * F x - a
def smoothF (x : ℝ) : ℝ := F x - (if 0 ≤ x then 1 else 0)

lemma F_abs (x : ℝ) : |F x| ≤ 1/2 := by
  unfold F
  split_ifs with h
  · rw [abs_of_nonneg (tailF_bounds h).1]; exact (tailF_bounds h).2
  · have h' := tailF_bounds (neg_nonneg.mpr (le_of_not_ge h))
    rw [abs_neg, abs_of_nonneg h'.1]; exact h'.2

lemma J_abs_eq (x : ℝ) : J x = tailJ |x| := by
  unfold J F tailJ
  split_ifs with h
  · rw [abs_of_nonneg h]
  · rw [abs_of_neg (lt_of_not_ge h)]; ring

lemma J_lip (x y : ℝ) : |J x - J y| ≤ |x-y| := by
  rw [J_abs_eq, J_abs_eq]
  exact (tailJ_lip (abs_nonneg _) (abs_nonneg _)).trans (abs_abs_sub_abs_le_abs_sub x y)

lemma tail_error {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |tailF x - tailF y - (x-y)*tailJ y| ≤ (x-y)^2 := by
  rw [abs_of_nonneg (by linarith [tail_support hx hy])]
  have h := mul_le_mul_of_nonneg_left (tailJ_lip hx hy) (abs_nonneg (x-y))
  rw [← abs_mul, ← sq, sq_abs] at h
  linarith [tail_support hy hx, le_abs_self ((x-y)*(tailJ x-tailJ y))]

lemma smooth_pos {x : ℝ} (h : 0 ≤ x) : smoothF x = tailF x - 1 := by simp [smoothF, F, h]

lemma smooth_neg {x : ℝ} (h : x ≤ 0) : smoothF x = -tailF (-x) := by
  rcases h.eq_or_lt with rfl | h
  · norm_num [smoothF, F, tailF_zero]
  · simp [smoothF, F, not_le.mpr h]

lemma smooth_side {x y : ℝ} (h : (0 ≤ x ∧ 0 ≤ y) ∨ (x ≤ 0 ∧ y ≤ 0)) :
    |smoothF x - smoothF y - (x-y)*J y| ≤ (x-y)^2 := by
  rw [J_abs_eq]
  rcases h with ⟨hx,hy⟩ | ⟨hx,hy⟩
  · rw [smooth_pos hx, smooth_pos hy, abs_of_nonneg hy, sub_sub_sub_cancel_right]
    exact tail_error hx hy
  · rw [smooth_neg hx, smooth_neg hy, abs_of_nonpos hy]
    rw [show -tailF (-x) - -tailF (-y) - (x-y)*tailJ (-y) =
      -(tailF (-x) - tailF (-y) - (-x - -y)*tailJ (-y)) by ring, abs_neg]
    exact (tail_error (neg_nonneg.mpr hx) (neg_nonneg.mpr hy)).trans (le_of_eq (by ring))

lemma smooth_error (x y : ℝ) : |smoothF x - smoothF y - (x-y)*J y| ≤ (x-y)^2 := by
  by_cases h : (0 ≤ x ∧ 0 ≤ y) ∨ (x ≤ 0 ∧ y ≤ 0)
  · exact smooth_side h
  have hx := smooth_side (x := x) (y := 0) (by grind)
  have hy := smooth_side (x := 0) (y := y) (by grind)
  have he : |x| * |y| = -(x*y) := by
    rw [← abs_mul, abs_of_nonpos]
    rcases le_total 0 x with hx' | hx'
    · exact mul_nonpos_of_nonneg_of_nonpos hx' (by grind)
    · exact mul_nonpos_of_nonpos_of_nonneg hx' (by grind)
  have hj := mul_le_mul_of_nonneg_left (J_lip 0 y) (abs_nonneg x)
  rw [zero_sub, abs_neg, he, ← abs_mul] at hj
  have hs := (abs_nonneg _).trans hj
  have hd : smoothF x - smoothF y - (x-y)*J y =
      (smoothF x - smoothF 0 - (x-0)*J 0) + (smoothF 0 - smoothF y - (0-y)*J y) + x*(J 0-J y) := by ring
  rw [hd]
  refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add hx hy)) hj).trans ?_)
  linarith

/-- Endpoint rule, with the jump assigned to the nonnegative side. -/
lemma stein_edge {x y c : ℝ} (hc : 0 ≤ c) (he : x-y = 2*c) :
    |(F x - F y)/2 - (if y < 0 ∧ 0 ≤ x then 1 else 0)/2 - c*((J x + J y)/2)| ≤ 2*c^2 := by
  have h : smoothF x - smoothF y = F x - F y - (if y < 0 ∧ 0 ≤ x then 1 else 0) := by
    unfold smoothF; split_ifs <;> grind
  have h₁ := abs_le.mp (smooth_error x y)
  have h₂ := abs_le.mp (smooth_error y x)
  rw [h, he] at h₁
  rw [← neg_sub (smoothF x), h, ← neg_sub x, he] at h₂
  rw [abs_le]; constructor <;> linarith

end
end Halfspace.X
