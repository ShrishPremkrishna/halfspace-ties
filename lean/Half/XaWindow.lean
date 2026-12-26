import Half.XaTail

/-! # A Gaussian bound on each interval between possible resonances -/

namespace Halfspace.X
open Real Finset MeasureTheory Filter

variable {n : ℕ} {a : Fin n → ℝ}

/-- The quadratic at a nearest integer is exact until the nearest integer changes.
A crossing requires a large initial residual, so the error can be charged to its square. -/
lemma dpi_quad (x v : ℝ) (hv : |v| ≤ 0.01) :
    (x - π * round (x / π) + v) ^ 2 ≤ dpi (x + v) ^ 2 + 4 * |v| * dpi x ^ 2 := by
  set r := x - π * round (x / π)
  have hr : |r| = dpi x := rfl
  have he : dpi (r + v) = dpi (x + v) := by
    rw [show r + v = x + v - (round (x / π)) • π by
      rw [zsmul_eq_mul]; unfold r; ring, periodic_dpi.sub_zsmul_eq]
  by_cases h : dpi x ≤ 1
  · have h1 : |r + v| ≤ π / 2 := (abs_add_le _ _).trans (by linarith [pi_gt_three])
    rw [← he, dpi_eq h1, sq_abs]
    exact le_add_of_nonneg_right (by positivity)
  · push Not at h
    have h1 : dpi x - |v| ≤ dpi (x + v) := by
      have := dpi_add_le_add (x + v) (-v)
      rw [add_neg_cancel_right, dpi_neg_eq] at this
      linarith [dpi_le_abs_self v]
    have h2 := pow_le_pow_left₀ (by linarith) h1 2
    have h3 := pow_le_pow_left₀ (abs_nonneg _) (abs_add_le r v) 2
    rw [sq_abs, hr] at h3
    have h4 := mul_le_mul_of_nonneg_left (show dpi x ≤ dpi x ^ 2 by nlinarith) (abs_nonneg v)
    linarith

lemma window_quad (ha : ∑ i, a i ^ 2 = 1) (hd : ∀ i, |a i| ≤ 0.00013)
    {r : ℝ} (hr : D a r ≤ 5) (ho : dot (fun i => r * a i - π * round (r * a i / π)) a = 0)
    {t : ℝ} (ht : |t - r| ≤ 21) :
    D a r ^ 2 + 0.99 * (t - r) ^ 2 - 0.005 ≤ D a t ^ 2 := by
  set y := t - r
  set b : Fin n → ℝ := fun i => r * a i - π * round (r * a i / π)
  have hpt : ∀ i, ((b + y • a) i) ^ 2 ≤ dpi (t * a i) ^ 2 + 0.00052 * |y| * dpi (r * a i) ^ 2 := by
    intro i
    have hv : |y * a i| ≤ |y| * 0.00013 := by rw [abs_mul]; gcongr; exact hd i
    have h := dpi_quad (r * a i) (y * a i) (by linarith)
    rw [show r * a i + y * a i = t * a i by unfold y; ring] at h
    refine h.trans (add_le_add le_rfl ?_)
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  have hsum := sum_le_sum fun i (_ : i ∈ univ) => hpt i
  have he : dot b b = D a r ^ 2 := by
    rw [D_sq_eq, dot_self_eq]
    exact sum_congr rfl fun i _ => by rw [dpi, sq_abs]
  rw [← dot_self_eq, dot_add_self, dot_smul_right, dot_smul_left, dot_smul_right,
    he, ho, dot_self_eq a, ha, sum_add_distrib, ← mul_sum, ← D_sq_eq, ← D_sq_eq] at hsum
  have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_D a r) hr 2) (abs_nonneg y)
  have hs := sq_nonneg (|y| - 0.65)
  rw [sub_sq, sq_abs] at hs
  linarith

/-- The small part of the integrand is handled once on the entire half-line. -/
noncomputable def remTail (a : Fin n → ℝ) (t : ℝ) : ℝ :=
  exp (-(D a t) ^ 2 / 2) / t ^ 2 - 0.0001 * (exp (-(1 / 8) * D a t ^ 2) / t ^ 2)

lemma remTail_int (a : Fin n → ℝ) {T : ℝ} (hT : 0 < T) :
    IntegrableOn (remTail a) (Set.Ioi T) := by
  have hi := tail_integrable a (by norm_num : (0 : ℝ) ≤ 1 / 2) hT
  simp only [gauss_form] at hi
  exact hi.sub ((tail_integrable a (by norm_num : (0 : ℝ) ≤ 1 / 8) hT).const_mul _)

lemma remTail_nonpos {t : ℝ} (ht : 5 ≤ D a t) : remTail a t ≤ 0 := by
  have h9 : (2.71 : ℝ) ^ 9 ≤ exp 9 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.71) (by linarith [exp_one_gt_d9] : 2.71 ≤ exp 1) 9
    rw [← exp_natCast_mul] at h
    norm_num at h ⊢
    exact h
  have h10 : 10000 ≤ exp (75 / 8) := by
    rw [show (75 : ℝ) / 8 = 9 + 3 / 8 by norm_num, exp_add]
    refine le_trans ?_ (mul_le_mul h9 (add_one_le_exp (3 / 8)) (by norm_num) (exp_pos _).le)
    norm_num
  have hh : exp (-(75 / 8)) ≤ 0.0001 := by
    rw [exp_neg, inv_le_comm₀ (exp_pos _) (by norm_num)]
    norm_num; exact h10
  unfold remTail
  rw [sub_nonpos, mul_div_assoc']
  refine div_le_div_of_nonneg_right (le_trans ?_ (mul_le_mul_of_nonneg_right hh (exp_pos _).le)) (sq_nonneg _)
  rw [← exp_add, exp_le_exp]
  nlinarith

lemma window_integral {L R T r c : ℝ} (hL : 0 < L) (hLR : L ≤ R)
    (hT : 0 < T) (hc : 0 ≤ c)
    (h : ∀ t ∈ Set.Ioc L R, D a t ≤ 5 →
      T ≤ t ∧ exp (-(D a t) ^ 2 / 2) ≤ c * exp (-0.495 * (t - r) ^ 2)) :
    ∫ t in Set.Ioc L R, remTail a t ≤ c * 2.52 / T ^ 2 := by
  have hgi := integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 0.495)
  have hg : ∫ t in Set.Ioc L R, exp (-0.495 * (t - r) ^ 2) ≤ 2.52 := by
    rw [← intervalIntegral.integral_of_le hLR, intervalIntegral.integral_comp_sub_right
      (fun t : ℝ => exp (-0.495 * t ^ 2)), intervalIntegral.integral_of_le (by linarith)]
    refine (setIntegral_le_integral hgi (Eventually.of_forall fun t => (exp_pos _).le)).trans ?_
    rw [integral_gaussian, sqrt_le_left (by norm_num), div_le_iff₀ (by norm_num)]
    linarith [pi_lt_d4]
  have hi := (remTail_int a hL).mono_set (show Set.Ioc L R ⊆ Set.Ioi L from Set.Ioc_subset_Ioi_self)
  have hc' : Continuous (fun t => c * exp (-0.495 * (t - r) ^ 2) / T ^ 2) := by fun_prop
  refine (setIntegral_mono_on hi hc'.integrableOn_Ioc measurableSet_Ioc ?_).trans ?_
  case refine_2 => rw [integral_div, integral_const_mul]; gcongr
  intro t ht
  by_cases hd : D a t ≤ 5
  · obtain ⟨hlt, hpt⟩ := h t ht hd
    refine (sub_le_self _ (by positivity : 0 ≤ 0.0001 * (exp (-(1 / 8) * D a t ^ 2) / t ^ 2))).trans ?_
    gcongr
  · exact (remTail_nonpos (le_of_not_ge hd)).trans (by positivity)

lemma exp_peak {x y : ℝ} (h : 0.99 * y ^ 2 - 0.005 ≤ x ^ 2) :
    exp (-x ^ 2 / 2) ≤ 1.005 * exp (-0.495 * y ^ 2) := by
  have he : exp 0.0025 ≤ 1.005 := by
    rw [← neg_neg (0.0025 : ℝ), exp_neg, inv_le_comm₀ (exp_pos _) (by norm_num)]
    linarith [add_one_le_exp (-0.0025)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right he (exp_pos _).le)
  rw [← exp_add, exp_le_exp]
  linarith

lemma exp_dip {x y : ℝ} (h : 1 + 0.99 * y ^ 2 - 0.005 ≤ x ^ 2) :
    exp (-x ^ 2 / 2) ≤ 0.64 * exp (-0.495 * y ^ 2) := by
  have he : exp (-0.49) ≤ 0.64 := by
    rw [exp_neg, inv_le_comm₀ (exp_pos _) (by norm_num)]
    linarith [quadratic_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.49)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right he (exp_pos _).le)
  rw [← exp_add, exp_le_exp]
  linarith

structure Window (a : Fin n → ℝ) (A U : ℝ) : Prop where
  unit : ∑ i, a i ^ 2 = 1
  bound : ∀ i, |a i| ≤ A
  pos : 0 < A
  small : A ≤ 0.00013
  start : 1 / A ≤ U
  sep : ∀ t, 1 / A ≤ t → t < U → 10 < D a t

variable {A U : ℝ}

lemma Window.large (h : Window a A U) : 7000 ≤ 1 / A := by
  rw [le_div_iff₀ h.pos]
  linarith [h.small]

lemma Window.close (h : Window a A U) {t s : ℝ} (ht : D a t ≤ 5) (hs : D a s ≤ 5)
    (hd : |t - s| < U) : |t - s| ≤ 10 := by
  have he : D a |t - s| ≤ 10 := by
    rcases abs_choice (t - s) with e | e
    · rw [e]; linarith [D_sub_le a t s]
    · rw [e, D_neg_eq]; linarith [D_sub_le a t s]
  have hl : |t - s| ≤ 1 / A := by
    by_contra! hc
    exact (h.sep _ hc.le hd).not_ge he
  rw [D_small a h.unit, abs_abs] at he
  · exact he
  intro i
  rw [abs_mul, abs_abs]
  calc _ ≤ 1 / A * A := mul_le_mul hl (h.bound i) (abs_nonneg _) (by have := h.pos; positivity)
    _ ≤ _ := by rw [div_mul_cancel₀ _ h.pos.ne']; linarith [pi_gt_three]

lemma Window.peak (h : Window a A U) {L : ℝ} {s : ℝ}
    (hs : s ∈ Set.Ioc L (L + U)) (hd : D a s ≤ 5) :
    ∃ r, |r - s| ≤ 11 ∧ D a r ≤ 5 ∧ ∀ t ∈ Set.Ioc L (L + U), D a t ≤ 5 →
      D a r ^ 2 + 0.99 * (t - r) ^ 2 - 0.005 ≤ D a t ^ 2 := by
  obtain ⟨r, hr, hdr, ho⟩ := exists_min a h.unit h.bound h.pos hd (by linarith [h.large])
  refine ⟨r, by linarith, hdr, fun t ht ht' => ?_⟩
  have hts := h.close ht' hd (abs_lt.mpr ⟨by linarith [ht.1, hs.2], by linarith [ht.2, hs.1]⟩)
  apply window_quad h.unit (fun i => (h.bound i).trans h.small) hdr ho
  linarith [abs_sub_le t s r, abs_sub_comm r s]

lemma Window.regular (h : Window a A U) {L T : ℝ} (hL : U ≤ L) (hT : 0 < T)
    (ht : ∀ t ∈ Set.Ioc L (L + U), D a t ≤ 5 → T ≤ t) :
    ∫ t in Set.Ioc L (L + U), remTail a t ≤ 2.54 / T ^ 2 := by
  have hU : 0 < U := by linarith [h.large, h.start]
  by_cases hx : ∃ s ∈ Set.Ioc L (L + U), D a s ≤ 5
  · obtain ⟨s, hs, hd⟩ := hx
    obtain ⟨r, -, -, hr⟩ := h.peak hs hd
    refine le_trans (window_integral (a := a) (r := r) (hU.trans_le hL) (by linarith) hT
      (by norm_num : (0 : ℝ) ≤ 1.005) ?_) (div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _))
    exact fun t ht' hd' => ⟨ht t ht' hd', exp_peak (by linarith [hr t ht' hd', sq_nonneg (D a r)])⟩
  · refine le_trans (setIntegral_nonpos measurableSet_Ioc ?_) (by positivity)
    exact fun t ht' => remTail_nonpos (le_of_not_ge fun hd => hx ⟨t, ht', hd⟩)

lemma Window.first (h : Window a A U) (hd : ∀ r ∈ Set.Icc U (1.4 * U), 1 < D a r) :
    ∫ t in Set.Ioc U (U + U), remTail a t ≤ 1.65 / U ^ 2 := by
  have hU : 0 < U := by linarith [h.large, h.start]
  by_cases hx : ∃ s ∈ Set.Ioc U (U + U), D a s ≤ 5 ∧ s ≤ 1.35 * U
  · obtain ⟨s, hs, hs', hcut⟩ := hx
    obtain ⟨r, hr, hdr, hr'⟩ := h.peak hs hs'
    have hmin : 1 ≤ D a r := by
      have hr1 := abs_le.mp hr
      have hr2 : 1 / A ≤ r := by
        by_contra! hn
        have h0 : 0 ≤ r := by linarith [hs.1, hr1.1, h.large, h.start]
        have hsmall : D a r = |r| := D_small a h.unit fun i => by
          rw [abs_mul, abs_of_nonneg h0]
          calc _ ≤ 1 / A * A := mul_le_mul hn.le (h.bound i) (abs_nonneg _) (by have := h.pos; positivity)
            _ ≤ _ := by rw [div_mul_cancel₀ _ h.pos.ne']; linarith [pi_gt_three]
        rw [hsmall, abs_of_nonneg h0] at hdr
        linarith [hs.1, hr1.1, h.large, h.start]
      have hr3 : U ≤ r := le_of_not_gt fun hr4 => by linarith [h.sep _ hr2 hr4]
      exact (hd r ⟨hr3, by linarith [hr1.2, h.large, h.start]⟩).le
    refine le_trans (window_integral (a := a) (r := r) hU (by linarith) hU
      (by norm_num : (0 : ℝ) ≤ 0.64) ?_) (div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _))
    exact fun t ht ht' => ⟨ht.1.le, exp_dip (by nlinarith [hr' t ht ht'])⟩
  · refine (h.regular le_rfl (show 0 < 1.35 * U by positivity)
      (fun t ht ht' => le_of_not_gt fun hlt => hx ⟨t, ht, ht', hlt.le⟩)).trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg U]

end Halfspace.X
