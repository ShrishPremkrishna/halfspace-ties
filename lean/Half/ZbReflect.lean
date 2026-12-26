import Half.ZbEndpoint

/-! # Integrating bounds at the reflected endpoint -/

namespace Halfspace.Z
open Real Finset MeasureTheory Filter X
variable {n : ℕ} {k : Fin n → ℤ} {d w : ℝ}

lemma reflect_le (f g : ℝ → ℝ) (hg : IntegrableOn g (Set.Ioi 0))
    (hn : ∀ u, 0 < u → 0 ≤ g u) (hb : ∀ u, 0 ≤ u → u ≤ π / 4 → |f (π / 2 - u)| ≤ g u) :
    (∫ u in Set.Ioc (π / 4) (π / 2), |f u|) ≤ ∫ u in Set.Ioi 0, g u := by
  have he := intervalIntegral.integral_comp_sub_left (a := 0) (b := π / 4) (fun u => |f u|) (π / 2)
  rw [sub_zero, show π / 2 - π / 4 = π / 4 by ring,
    intervalIntegral.integral_of_le (by positivity),
    intervalIntegral.integral_of_le (by linarith [pi_pos])] at he
  rw [← he]
  have hs : Set.Ioc 0 (π / 4) ⊆ Set.Ioi 0 := Set.Ioc_subset_Ioi_self
  refine le_trans ?_ (setIntegral_mono_set hg ?_ (Eventually.of_forall hs))
  · refine integral_mono_of_nonneg (Eventually.of_forall fun u => abs_nonneg _)
      (hg.mono_set hs) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu using hb u hu.1.le hu.2
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu using hn u hu

lemma gm_scaled {m c : ℝ} (hm : 0 < m) (hc : 0 < c) :
    √m * (∫ u in Set.Ioi (0:ℝ), exp (-(c * m / 2) * u ^ 2)) = √(π / 2) / √c := by
  rw [eq_div_iff (by positivity), ← gm0 (mul_pos hc hm), sqrt_mul hc.le]
  ring

lemma Double.shift_integral (h : Double k d) (v : Fin n → ℝ) (hv : dot v v = 1) :
    √(N k) * (∫ u in Set.Ioc (π / 4) (π / 2), |slF (kr k) v 0 0 u|) ≤ 0.121 := by
  have hn := h.pos
  have hg {c : ℝ} (hc : 0 < c) :
      IntegrableOn (fun u => exp (-(c * N k / 2) * u ^ 2)) (Set.Ioi 0) :=
    (integrable_exp_neg_mul_sq (by positivity)).integrableOn
  have hi := (hg (c := 0.7) (by norm_num)).const_mul 0.08
  have hj := (hg (c := 0.01) (by norm_num)).const_mul 0.00002
  have hb := reflect_le (slF (kr k) v 0 0) _ (hi.add hj)
    (fun u _ => by simp only [Pi.add_apply]; positivity) (fun u => h.shift_point v hv)
  simp only [Pi.add_apply] at hb
  rw [integral_add hi hj, integral_const_mul, integral_const_mul] at hb
  refine (mul_le_mul_of_nonneg_left hb (sqrt_nonneg _)).trans ?_
  rw [mul_add, mul_left_comm _ 0.08, mul_left_comm _ 0.00002,
    gm_scaled hn (by norm_num), gm_scaled hn (by norm_num)]
  have h1 : 0.836 ≤ √(0.7 : ℝ) := by rw [le_sqrt (by norm_num) (by norm_num)]; norm_num
  have h2 : 0.1 ≤ √(0.01 : ℝ) := by rw [le_sqrt (by norm_num) (by norm_num)]; norm_num
  calc _ ≤ (0.08 : ℝ) * (1.26 / 0.836) + 0.00002 * (1.26 / 0.1) := by gcongr <;> exact root_hi
    _ ≤ _ := by norm_num

lemma Double.plain_integral (h : Double k d) :
    √(N k) * (∫ u in Set.Ioc (π / 4) (π / 2), |psi (kr k) u|) ≤ 0.00024 := by
  have hn := h.pos
  have hm : 0 < 0.14 * N k := by positivity
  have hb := reflect_le (psi (kr k)) _ ((gm_int hm 4).const_mul ((0.026 * √(N k)) ^ 4))
    (fun _ _ => by positivity) (fun _ => h.plain_point)
  rw [integral_const_mul] at hb
  refine (mul_le_mul_of_nonneg_left hb (sqrt_nonneg _)).trans ?_
  have he := gm4 hm
  rw [sqrt_mul (by norm_num), mul_assoc] at he
  rw [mul_left_comm]
  have hc : 0.374 ≤ √(0.14 : ℝ) := by rw [le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hs := sqrt_pos.mpr hn
  calc _ = (0.026 : ℝ) ^ 4 * (3 * √(π / 2)) / (0.14 ^ 2 * √0.14) := by
          rw [show √(N k) * (∫ u in Set.Ioi (0:ℝ), u ^ 4 * exp (-(0.14 * N k / 2) * u ^ 2)) =
            (3 * √(π / 2) / (0.14 * N k) ^ 2) / √0.14 from
            (eq_div_iff (by positivity)).mpr (by rw [mul_comm]; exact he)]
          rw [mul_pow, show √(N k) ^ 4 = (N k) ^ 2 by rw [show 4 = 2 * 2 by rfl, pow_mul, sq_sqrt hn.le]]
          field_simp
    _ ≤ 0.026 ^ 4 * (3 * 1.26) / (0.14 ^ 2 * 0.374) := by gcongr; exact root_hi
    _ ≤ _ := by norm_num

lemma gm1 {m : ℝ} (hm : 0 < m) :
    ∫ u in Set.Ioi (0 : ℝ), u * exp (-(m / 2) * u ^ 2) = 1 / m := by
  have hd (u : ℝ) : HasDerivAt (fun u => -exp (-(m / 2) * u ^ 2) / m)
      (u * exp (-(m / 2) * u ^ 2)) u := by
    refine ((((hasDerivAt_pow 2 u).const_mul (-(m / 2))).exp.neg).div_const m).congr_deriv ?_
    norm_num
    field_simp
  have hi := gm_int hm 1
  simp only [pow_one] at hi
  have hj : IntegrableOn (fun u => -exp (-(m / 2) * u ^ 2) / m) (Set.Ioi (0:ℝ)) :=
    (integrable_exp_neg_mul_sq (by positivity)).integrableOn.neg.div_const _
  have hl := tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (a := 0) (fun u _ => hd u) hi hj
  rw [integral_Ioi_of_hasDerivAt_of_tendsto (hd 0).continuousAt.continuousWithinAt
    (fun u _ => hd u) hi hl]
  simp [neg_div]

lemma exp_pi_bound : exp (π ^ 2 / 8) ≤ 4 := by
  have hh : exp (1 / 4) ≤ 4 / 3 := by
    rw [← neg_neg (1 / 4 : ℝ), exp_neg, inv_le_comm₀ (exp_pos _) (by norm_num)]
    linarith [add_one_le_exp (-(1 / 4))]
  calc _ ≤ exp (1 + 1 / 4) := exp_le_exp.mpr (by nlinarith [pi_lt_d2, pi_pos])
    _ ≤ _ := by
      rw [exp_add]
      exact (mul_le_mul exp_one_lt_d9.le hh (exp_pos _).le (by norm_num)).trans (by norm_num)

lemma cot_bound (hw : 0 ≤ w) (hu : w ≤ π / 4) :
    |gS 0 (π / 2 - w)| ≤ 2 * w := by
  have hc : 1 / 2 ≤ cos w := by nlinarith [one_sub_sq_div_two_le_cos (x := w), pi_lt_four]
  rw [gS, ite_eq_left rfl, cos_pi_div_two_sub, sin_pi_div_two_sub,
    abs_div, abs_of_pos (by linarith : 0 < cos w), div_le_iff₀ (by linarith)]
  have hh := abs_sin_le_abs (x := w)
  rw [abs_of_nonneg hw] at hh
  nlinarith

lemma Double.sign_point (h : Double k d) (v : Fin n → ℝ) (hv : dot v v = 1)
    (hw : 0 ≤ w) (hu : w ≤ π / 4) :
    |sQ (kr k) v (π / 2 - w) * gS 0 (π / 2 - w)| ≤
      8 * (w * exp (-(0.5 * N k / 2) * w ^ 2)) +
      0.0004 * (w * exp (-(0.02 * N k / 2) * w ^ 2)) := by
  rw [abs_mul]
  refine (mul_le_mul ((sQ_le _ _ hv.le _).trans
    (mul_le_mul_of_nonneg_right exp_pi_bound (exp_pos _).le)) (cot_bound hw hu)
    (abs_nonneg _) (by positivity)).trans ?_
  rcases le_total (w * √(N k)) 20 with hl | hl
  · refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
    rw [show (8 : ℝ) * (w * exp (-(0.5 * N k / 2) * w ^ 2)) =
      4 * exp (-(0.5 * N k / 2) * w ^ 2) * (2 * w) by ring]
    gcongr 4 * exp ?_ * (2 * w)
    linarith [h.d_near hw hl]
  refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
  have hh := pow_le_pow_left₀ (by norm_num) hl 2
  rw [mul_pow, sq_sqrt h.pos.le] at hh
  have he : exp (-10) ≤ 0.00005 := (exp_small 10 (by norm_num)).trans (by norm_num)
  have hb : exp (-(1 / 4) * D (kr k) (π / 2 - w) ^ 2) ≤
      0.00005 * exp (-(0.02 * N k / 2) * w ^ 2) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right he (exp_pos _).le)
    rw [← exp_add, exp_le_exp]
    linarith [h.d_far hw hu]
  linarith [mul_le_mul_of_nonneg_right hb hw]

lemma Double.sign_integral (h : Double k d) (v : Fin n → ℝ) (hv : dot v v = 1) :
    √(N k) * (∫ u in Set.Ioc (π / 4) (π / 2), |sQ (kr k) v u * gS 0 u|) ≤ 0.00275 := by
  have hn := h.pos
  have hi := (gm_int (show 0 < 0.5 * N k by positivity) 1).const_mul 8
  have hj := (gm_int (show 0 < 0.02 * N k by positivity) 1).const_mul 0.0004
  simp only [pow_one] at hi hj
  have hb := reflect_le (fun u => sQ (kr k) v u * gS 0 u) _ (hi.add hj)
    (fun u hu => by simp only [Pi.add_apply]; positivity) (fun _ => h.sign_point v hv)
  simp only [Pi.add_apply] at hb
  rw [integral_add hi hj, integral_const_mul, integral_const_mul, gm1 (by positivity),
    gm1 (by positivity)] at hb
  refine (mul_le_mul_of_nonneg_left hb (sqrt_nonneg _)).trans ?_
  calc _ = 16.02 * z k := by
          unfold z
          have hs := sqrt_pos.mpr hn
          field_simp
          rw [sq_sqrt hn.le]
          ring
    _ ≤ _ := by linarith [h.small]

end Halfspace.Z
