import Half.XaPeak

/-! # Explicit concentration of the folded cosine integral -/

namespace Halfspace.X
open Real Finset Filter MeasureTheory
variable {n : ℕ} {k : Fin n → ℤ} {p : Fin 2} {d q : ℝ}

lemma root_lo : 1.25 ≤ √(π / 2) := by
  rw [le_sqrt (by norm_num) (by positivity)]
  linarith [pi_gt_d2]

lemma root_hi : √(π / 2) ≤ 1.26 := by
  rw [sqrt_le_left (by norm_num)]
  linarith [pi_lt_d2]

lemma exp_small {x : ℝ} (m : ℕ) (hx : x ≤ -(m : ℝ)) :
    exp x ≤ 1 / (2.71 : ℝ) ^ m := by
  rw [one_div]
  refine (exp_le_exp.mpr hx).trans ?_
  rw [exp_neg]
  apply inv_anti₀ (by positivity)
  have he := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.71) (by linarith [exp_one_gt_d9] : 2.71 ≤ exp 1) m
  rwa [← exp_natCast_mul, mul_one] at he

lemma peak_half (hq : Peak k q) (h : Profile k p d) :
    √(N k) * (∫ u in Set.Ioc (1 / q) (π / 2), exp (-(1 / 2) * D (kr k) u ^ 2) / u ^ 2) ≤
      1 / 10 ^ 11 := by
  have hq0 := hq.pos
  have ha : 0 < 1 / q := by positivity
  have hi := far_int (kr k) (1 / 2) ha (π / 2)
  have hj := (far_int (kr k) (1 / 8) ha (π / 2)).const_mul (1 / 10 ^ 14)
  have hm := setIntegral_mono_on hi hj measurableSet_Ioc fun u hu => by
    have hg := hq.gap h hu
    have he : exp (-(3 / 8) * D (kr k) u ^ 2) ≤ 1 / 10 ^ 14 :=
      (exp_small 33 (by push_cast; nlinarith)).trans (by norm_num)
    rw [mul_div_assoc']
    refine div_le_div_of_nonneg_right (le_trans ?_ (mul_le_mul_of_nonneg_right he (exp_pos _).le)) (sq_nonneg _)
    rw [← exp_add]
    exact le_of_eq (by congr 1; ring)
  rw [integral_const_mul] at hm
  have hu := mul_le_mul_of_nonneg_left hm (sqrt_nonneg (N k))
  linarith [peak_tail hq h]

lemma conc_far (hq : Peak k q) (h : Profile k p d) (φ : ℝ → ℝ)
    (hi : IntegrableOn (fun u => psi (kr k) u * φ u) (Set.Ioc 0 (π / 2)))
    (hb : ∀ u ∈ Set.Ioc 0 (π / 2), |φ u| ≤ 10) :
    √(N k) * |∫ u in Set.Ioc (1 / q) (π / 2), psi (kr k) u * φ u| ≤ 4 / 10 ^ 10 := by
  have hq0 := hq.pos
  have ha : 0 < 1 / q := by positivity
  have hi' := hi.mono_set (Set.Ioc_subset_Ioc ha.le (le_refl _))
  have hj := (far_int (kr k) (1 / 2) ha (π / 2)).const_mul 40
  have hh := abs_integral_le_integral_abs.trans (setIntegral_mono_on hi'.abs hj measurableSet_Ioc fun u hu => by
    have hu0 := ha.trans hu.1
    have hu2 : u ^ 2 ≤ 4 := by nlinarith [hu.2, pi_lt_four]
    rw [abs_mul, mul_div_assoc', le_div_iff₀ (by positivity)]
    calc _ ≤ exp (-(1 / 2) * D (kr k) u ^ 2) * 10 * 4 := by
            gcongr
            · exact psi_le _ _
            · exact hb _ ⟨hu0, hu.2⟩
      _ = _ := by ring)
  rw [integral_const_mul] at hh
  linarith [mul_le_mul_of_nonneg_left hh (sqrt_nonneg (N k)), peak_half hq h]

lemma gaussian_trunc (hq : Peak k q) (h : Profile k p d) :
    |√(N k) * (∫ u in Set.Ioc 0 (1 / q), exp (-(N k / 2) * u ^ 2)) - √(π / 2)| ≤ 2.5 / 10 ^ 8 := by
  have hq0 := hq.pos
  have ha : 0 < 1 / q := by positivity
  have hp := h.pos
  have hi : IntegrableOn (fun u => exp (-(N k / 2) * u ^ 2)) (Set.Ioi (0 : ℝ)) :=
    (integrable_exp_neg_mul_sq (by positivity)).integrableOn
  have e := setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
    (hi.mono_set (show Set.Ioc 0 (1 / q) ⊆ Set.Ioi 0 from Set.Ioc_subset_Ioi_self))
    (hi.mono_set (Set.Ioi_subset_Ioi ha.le))
  rw [Set.Ioc_union_Ioi_eq_Ioi ha.le] at e
  rw [← gm0 hp, e, mul_add, sub_add_cancel_left, abs_neg, abs_of_nonneg
    (mul_nonneg (sqrt_nonneg _) (integral_nonneg fun _ => (exp_pos _).le))]
  have h1 := gm_tail hp ha 0
  simp only [pow_zero, one_mul, zero_add, show 1 / (1 / q) ^ 2 = q ^ 2 by field_simp] at h1
  refine (mul_le_mul_of_nonneg_left h1 (sqrt_nonneg _)).trans ?_
  rw [mul_left_comm, gm2 hp, ← mul_div_assoc, mul_div_right_comm]
  exact (mul_le_mul (hq.ratio h) root_hi (sqrt_nonneg _) (by positivity)).trans (by norm_num)

lemma conc_near (hq : Peak k q) (h : Profile k p d) (φ : ℝ → ℝ) (c : ℝ)
    (hc : |c| ≤ 1 / 2) (hφ : ∀ u ∈ Set.Ioc 0 (π / 2), |φ u - c| ≤ 3 * u ^ 2)
    (hi : IntegrableOn (fun u => psi (kr k) u * φ u) (Set.Ioc 0 (π / 2))) :
    √(N k) * |(∫ u in Set.Ioc 0 (1 / q), psi (kr k) u * φ u) -
      c * ∫ u in Set.Ioc 0 (1 / q), exp (-(N k / 2) * u ^ 2)| ≤ 1 / 10 ^ 12 := by
  have hp := h.pos
  have hq0 := hq.pos
  have ha : 0 < 1 / q := by positivity
  set G : ℝ → ℝ := fun u => exp (-(N k / 2) * u ^ 2)
  have hG : Integrable G := integrable_exp_neg_mul_sq (by positivity)
  have hsa : Set.Ioc 0 (1 / q) ⊆ Set.Ioi 0 := Set.Ioc_subset_Ioi_self
  have i1 := hi.mono_set (Set.Ioc_subset_Ioc le_rfl hq.end_le)
  have i2 : IntegrableOn (fun u => c * G u) (Set.Ioc 0 (1 / q)) := (hG.const_mul _).integrableOn
  have i3 : IntegrableOn (fun u => 3 * (u ^ 2 * G u)) (Set.Ioi (0 : ℝ)) := (gm_int hp 2).const_mul _
  have i4 : IntegrableOn (fun u => N k * (u ^ 4 * G u)) (Set.Ioi (0 : ℝ)) := (gm_int hp 4).const_mul _
  have ht : ∀ u ∈ Set.Ioc 0 (1 / q), |psi (kr k) u * φ u - c * G u| ≤
      3 * (u ^ 2 * G u) + N k * (u ^ 4 * G u) := by
    intro u hu
    have hu0 := hu.1
    have h1 (i) : |u * kr k i| ≤ 1 := by
      rw [abs_mul, abs_of_pos hu0]
      exact (mul_le_mul hu.2 (hq.bound i) (abs_nonneg _) ha.le).trans_eq (div_mul_cancel₀ _ hq0.ne')
    have h2 : |psi (kr k) u| ≤ G u := by
      refine (psi_le _ _).trans ?_
      have he : D (kr k) u ^ 2 = u ^ 2 * N k := by
        rw [D_sq_eq, N, mul_sum]
        exact sum_congr rfl fun i _ => by rw [dpi_eq ((h1 i).trans (by linarith [pi_gt_three])), sq_abs, mul_pow]
      rw [he]; unfold G; exact le_of_eq (by congr 1; ring)
    have h3 : |psi (kr k) u - G u| ≤ G u * (10 * N k * u ^ 4 / 6) :=
      (near_diff_le (kr k) (N := N k) rfl rfl h1).trans (by unfold G; gcongr; exact profile_four h)
    have h4 := hφ u ⟨hu.1, hu.2.trans hq.end_le⟩
    have h5 : 0 ≤ G u := (exp_pos _).le
    rw [show psi (kr k) u * φ u - c * G u = psi (kr k) u * (φ u - c) + c * (psi (kr k) u - G u) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    calc _ ≤ G u * (3 * u ^ 2) + 1 / 2 * (G u * (10 * N k * u ^ 4 / 6)) := by gcongr
      _ ≤ _ := by linarith [show 0 ≤ N k * (u ^ 4 * G u) by positivity]
  rw [← integral_const_mul, ← integral_sub i1 i2]
  have hh := abs_integral_le_integral_abs.trans (setIntegral_mono_on (i1.sub i2).abs
    ((i3.add i4).mono_set hsa) measurableSet_Ioc ht)
  have hh' := hh.trans (setIntegral_mono_set (i3.add i4) (Eventually.of_forall fun u => by
    simp only [Pi.add_apply, G]; positivity) (Eventually.of_forall hsa))
  simp only [Pi.add_apply, Pi.sub_apply] at hh'
  rw [integral_add i3 i4, integral_const_mul, integral_const_mul] at hh'
  refine (mul_le_mul_of_nonneg_left hh' (sqrt_nonneg _)).trans ?_
  unfold G
  rw [mul_add, mul_left_comm _ 3, mul_left_comm _ (N k), gm2 hp, gm4 hp]
  calc _ = 6 * (1 / N k) * √(π / 2) := by field_simp; ring
    _ ≤ 6 * (4 / 10 ^ 16) * 1.26 := by gcongr 6 * ?_ * ?_; exacts [profile_inv h, root_hi]
    _ ≤ _ := by norm_num

theorem concentration (h : Profile k p d) (φ : ℝ → ℝ) (c : ℝ)
    (hc : |c| ≤ 1 / 2) (hm : Measurable φ) (hφ : ∀ u ∈ Set.Ioc 0 (π / 2), |φ u - c| ≤ 3 * u ^ 2) :
    IntegrableOn (fun u => psi (kr k) u * φ u) (Set.Ioc 0 (π / 2)) ∧
    |√(N k) * (∫ u in Set.Ioc 0 (π / 2), psi (kr k) u * φ u) - c * √(π / 2)| ≤ 1.5 / 10 ^ 8 := by
  obtain ⟨q, hq⟩ := peak_exists h
  have hq0 := hq.pos
  have ha : 0 < 1 / q := by positivity
  have hb : ∀ u ∈ Set.Ioc 0 (π / 2), |φ u| ≤ 10 := by
    intro u hu
    have h1 : u ≤ 1.6 := by linarith [hu.2, pi_lt_d2]
    linarith [abs_sub_abs_le_abs_sub (φ u) c, hφ u hu, pow_le_pow_left₀ hu.1.le h1 2]
  have hi : IntegrableOn (fun u => psi (kr k) u * φ u) (Set.Ioc 0 (π / 2)) := by
    refine Measure.integrableOn_of_bounded (M := 10) (by simp) ((psi_cont _).measurable.mul hm).aestronglyMeasurable ?_
    filter_upwards [self_mem_ae_restrict measurableSet_Ioc] with u hu
    rw [norm_mul, norm_eq_abs, norm_eq_abs]
    exact (mul_le_of_le_one_left (abs_nonneg _) (psi_abs_le_one _ _)).trans (hb _ hu)
  refine ⟨hi, ?_⟩
  have h1 := conc_near hq h φ c hc hφ hi
  have h2 := conc_far hq h φ hi hb
  have h3 := mul_le_mul hc (gaussian_trunc hq h) (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at h3
  rw [← abs_of_nonneg (sqrt_nonneg (N k)), ← abs_mul] at h1 h2
  have e := setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
    (hi.mono_set (Set.Ioc_subset_Ioc le_rfl hq.end_le)) (hi.mono_set (Set.Ioc_subset_Ioc ha.le le_rfl))
  rw [Set.Ioc_union_Ioc_eq_Ioc ha.le hq.end_le] at e
  rw [e]
  rw [abs_le] at h1 h2 h3 ⊢
  constructor <;> linarith

end Halfspace.X
