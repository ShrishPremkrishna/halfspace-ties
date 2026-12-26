import Half.XaConcentration

/-! # A single cosine test on the central slice -/

namespace Halfspace.X
open Real Finset MeasureTheory Filter
variable {n : ℕ} {k : Fin n → ℤ} {d : ℝ}

lemma exp_half : exp (-0.4999) ≤ 0.607 := by
  have h1 : exp (-0.5) ≤ 0.6066 := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [sq, ← exp_add, show (-0.5 : ℝ) + -0.5 = -1 by norm_num, exp_neg,
      inv_le_comm₀ (exp_pos _) (by norm_num)]
    linarith [exp_one_gt_d9]
  have h2 : exp 0.0001 ≤ 1.0002 := by
    rw [← neg_neg (0.0001 : ℝ), exp_neg, inv_le_comm₀ (exp_pos _) (by norm_num)]
    linarith [add_one_le_exp (-0.0001)]
  rw [show (-0.4999 : ℝ) = -0.5 + 0.0001 by norm_num, exp_add]
  exact (mul_le_mul h1 h2 (exp_pos _).le (by norm_num)).trans (by norm_num)

lemma central_near (h : Profile k 0 d) (v : Fin n → ℝ) (hv : dot v v = 1)
    (hk : |dot (kr k) v| ≤ 4) {u : ℝ} (hu : |u| ≤ 20 * z k) :
    slF (kr k) v 0 0 u ≤ 0.607 * exp (-(N k / 2) * u ^ 2) := by
  have h1 (i) : |u * kr k i + v i| ≤ π / 2 := by
    have hki : 0 ≤ kr k i := by unfold kr; exact_mod_cast h.nn i
    have hvi : |v i| ≤ 1 := by
      apply le_of_sq_le_sq _ zero_le_one
      rw [sq_abs, one_pow, ← hv]
      exact sq_le_dot v i
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg hki]
    linarith [mul_le_mul_of_nonneg_right hu hki, h.bound i, h.d_le, pi_gt_three]
  have h2 : ∑ i, (u * kr k i + v i) ^ 2 = u ^ 2 * N k + 2 * u * dot (kr k) v + 1 := by
    change (∑ i, ((u • kr k + v) i) ^ 2) = _
    rw [← dot_self_eq, dot_add_self, dot_smul_left, dot_smul_right, dot_smul_left,
      dot_self_eq (kr k), hv, N]
    ring
  have h3 : |u * dot (kr k) v| ≤ 0.0001 := by
    rw [abs_mul]
    exact (mul_le_mul (hu.trans (mul_le_mul_of_nonneg_left h.small (by norm_num))) hk
      (abs_nonneg _) (by norm_num)).trans (by norm_num)
  rw [slF_eq, zero_mul, sub_zero, cos_zero, one_mul]
  refine (le_abs_self _).trans ?_
  rw [abs_prod]
  calc _ ≤ ∏ i, exp (-((u * kr k i + v i) ^ 2) / 2) := by
          refine prod_le_prod₀ (fun i _ => abs_nonneg _) fun i _ => ?_
          have := abs_cos_le (u * kr k i + v i)
          rwa [dpi_eq (h1 i), sq_abs] at this
    _ ≤ exp (-0.4999) * exp (-(N k / 2) * u ^ 2) := by
      rw [← exp_sum, ← sum_div, sum_neg_distrib, h2, ← exp_add, exp_le_exp]
      linarith [(abs_le.mp h3).1]
    _ ≤ _ := mul_le_mul_of_nonneg_right exp_half (exp_pos _).le

lemma central_far (h : Profile k 0 d) {u : ℝ} (hu : 20 * z k ≤ |u|) (hu' : |u| ≤ π / 2) :
    9.5 ≤ D (kr k) u := by
  have he : D (kr k) |u| = D (kr k) u := by
    rcases abs_choice u with e | e
    · rw [e]
    · rw [e, D_neg_eq]
  rw [← he]
  by_cases hx : ∃ i, 1 ≤ |u| * kr k i
  · exact h.gap _ ⟨abs_nonneg _, hu'⟩ hx
  push Not at hx
  have h1 : D (kr k) |u| ^ 2 = |u| ^ 2 * N k := by
    rw [D_sq_eq, N, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    have hi : 0 ≤ kr k i := by unfold kr; exact_mod_cast h.nn i
    rw [dpi_eq (by rw [abs_of_nonneg (by positivity : 0 ≤ |u| * kr k i)]; linarith [hx i, pi_gt_three]),
      sq_abs, mul_pow]
  rw [z, mul_one_div, div_le_iff₀ (sqrt_pos.mpr h.pos)] at hu
  have h2 := pow_le_pow_left₀ (by norm_num) hu 2
  rw [mul_pow, sq_sqrt h.pos.le] at h2
  nlinarith [zero_le_D (kr k) |u|]

lemma central_point (h : Profile k 0 d) (v : Fin n → ℝ) (hv : dot v v = 1)
    (hk : |dot (kr k) v| ≤ 4) {u : ℝ} (hu : |u| ≤ π / 2) :
    slF (kr k) v 0 0 u ≤ 0.607 * exp (-(N k / 2) * u ^ 2) +
      0.00005 * exp (-(1 / 8) * D (kr k) u ^ 2) := by
  rcases le_total |u| (20 * z k) with h1 | h1
  · exact (central_near h v hv hk h1).trans (le_add_of_nonneg_right (by positivity))
  have h2 := central_far h h1 hu
  have h3 : exp (1 / 2 - D (kr k) u ^ 2 / 8) ≤ 0.00005 :=
    (exp_small 10 (by push_cast; nlinarith)).trans (by norm_num)
  refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
  refine (le_abs_self _).trans ((slF_le _ _ _ _ _).trans ?_)
  rw [hv]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h3 (exp_pos _).le)
  rw [← exp_add, ← exp_add]
  exact le_of_eq (by congr 1; ring)

lemma central_period (h : Profile k 0 d) :
    √(N k) * (∫ u in Set.Ioc 0 (π / 2), exp (-(1 / 8) * D (kr k) u ^ 2)) ≤ 16 := by
  have hn := h.pos
  have hk : k ≠ 0 := by
    intro e
    simp [N, kr, e] at hn
  have hh := holder_period k hk (by norm_num : (0 : ℝ) < 1 / 8)
  rw [intervalIntegral.integral_of_le pi_pos.le] at hh
  have hi := (exp_D_cont (kr k) (1 / 8)).integrableOn_Ioc (a := 0) (b := π) (μ := volume)
  have hm := setIntegral_mono_set hi (Eventually.of_forall (fun u => (exp_pos _).le))
    (Eventually.of_forall (Set.Ioc_subset_Ioc_right (by linarith [pi_pos] : π / 2 ≤ π)))
  refine (mul_le_mul_of_nonneg_left (hm.trans hh) (sqrt_nonneg (N k))).trans ?_
  change √(N k) * (√(π * (∑ i, kr k i ^ 4) / (1 / 8)) / N k) ≤ 16
  rw [← mul_div_assoc, div_le_iff₀ hn, ← sqrt_mul hn.le, sqrt_le_left (by positivity)]
  have h1 := mul_le_mul pi_lt_d2.le (profile_four h) (by positivity) (by norm_num)
  linarith [mul_le_mul_of_nonneg_left h1 hn.le, sq_nonneg (N k)]

lemma central_integral (h : Profile k 0 d) (v : Fin n → ℝ) (hv : dot v v = 1)
    (hk : |dot (kr k) v| ≤ 4) :
    √(N k) * (∫ u in Set.Ioc 0 (π / 2), slF (kr k) v 0 0 u + slF (kr k) v 0 0 (-u)) ≤
      2 * 0.608 * √(π / 2) := by
  have hp := h.pos
  set I := Set.Ioc (0 : ℝ) (π / 2)
  set G : ℝ → ℝ := fun u => exp (-(N k / 2) * u ^ 2)
  set R : ℝ → ℝ := fun u => exp (-(1 / 8) * D (kr k) u ^ 2)
  have hg : IntegrableOn G (Set.Ioi 0) := (integrable_exp_neg_mul_sq (by positivity)).integrableOn
  have hr : IntegrableOn R I := (exp_D_cont _ _).integrableOn_Ioc
  have hi : IntegrableOn G I := hg.mono_set Set.Ioc_subset_Ioi_self
  have hf := slF_cont (kr k) v 0 0
  have hj : IntegrableOn (fun u => slF (kr k) v 0 0 u + slF (kr k) v 0 0 (-u)) I :=
    (hf.add (hf.comp continuous_neg)).integrableOn_Ioc
  have hpt : ∀ u ∈ I, slF (kr k) v 0 0 u + slF (kr k) v 0 0 (-u) ≤
      1.214 * G u + 0.0001 * R u := by
    intro u hu
    have h1 := central_point h v hv hk (show |u| ≤ π / 2 by rw [abs_of_pos hu.1]; exact hu.2)
    have h2 := central_point h v hv hk (show |-u| ≤ π / 2 by rw [abs_neg, abs_of_pos hu.1]; exact hu.2)
    rw [neg_sq, D_neg_eq] at h2
    unfold G R
    linarith
  have hsum := setIntegral_mono_on hj ((hi.const_mul 1.214).add (hr.const_mul 0.0001)) measurableSet_Ioc hpt
  simp only [Pi.add_apply] at hsum
  rw [integral_add (hi.const_mul _) (hr.const_mul _), integral_const_mul, integral_const_mul] at hsum
  have hgl : √(N k) * (∫ u in I, G u) ≤ √(π / 2) := by
    rw [← gm0 hp]
    exact mul_le_mul_of_nonneg_left (setIntegral_mono_set hg (Eventually.of_forall fun u => (exp_pos _).le)
      (Eventually.of_forall (show I ⊆ Set.Ioi 0 from Set.Ioc_subset_Ioi_self))) (sqrt_nonneg _)
  have hrl : √(N k) * (∫ u in I, R u) ≤ 16 := central_period h
  linarith [mul_le_mul_of_nonneg_left hsum (sqrt_nonneg (N k)), root_lo]

lemma slice_formula (h : Profile k 0 d) (v : Fin n → ℝ) :
    Ex (fun x => cos (lin v x) * (if lin (kr k) x = 0 then 1 else 0)) / P k =
      √(N k) * (∫ u in Set.Ioc 0 (π / 2), slF (kr k) v 0 0 u + slF (kr k) v 0 0 (-u)) /
      (2 * √(π / 2)) := by
  have h1 := slice_eq k v 0 0 (by simpa using h.par)
  rw [intervalIntegral.integral_of_le (by positivity)] at h1
  simp only [add_zero, Int.cast_zero] at h1
  have hk : k0 = 2 / π * √(π / 2) := by rw [← gm0 h.pos, gauss_half h.pos]; ring
  have hs := sqrt_pos.mpr h.pos
  unfold kr
  rw [h1, P, z, hk]
  field_simp

lemma central_mass (h : Profile k 0 d) :
    0.999 ≤ Ex (fun x => if lin (kr k) x = 0 then (1 : ℝ) else 0) / P k := by
  have he := slice_formula h 0
  have h1 (u : ℝ) : slF (kr k) 0 0 0 u = psi (kr k) u := by simp [slF_eq, psi]
  have h2 (u : ℝ) : psi (kr k) (-u) = psi (kr k) u := by simp [psi]
  simp only [lin_zero, cos_zero, one_mul, h1, h2, ← two_mul, integral_const_mul] at he
  obtain ⟨-, hh⟩ := concentration h (fun _ => 1 / 2) (1 / 2) (by norm_num) (by fun_prop)
    (fun u _ => by rw [sub_self, abs_zero]; positivity)
  rw [integral_mul_const] at hh
  rw [he, le_div_iff₀ (by positivity)]
  linarith [(abs_le.mp hh).1, root_lo]

theorem central (h : Profile k 0 d) : Central k := by
  refine ⟨central_mass h, fun v hv hk => ?_⟩
  have hc : Ex (fun x => cos (lin v x) * (if lin (kr k) x = 0 then 1 else 0)) / P k ≤ 0.608 := by
    rw [slice_formula h, div_le_iff₀ (by positivity)]
    linarith [central_integral h v hv hk]
  have hpt (x : Cube n) : (if lin (kr k) x = 0 then (1 : ℝ) else 0) -
      cos (lin v x) * (if lin (kr k) x = 0 then 1 else 0) ≤
      |lin v x| * (if lin (kr k) x = 0 then 1 else 0) := by
    have h1 := abs_cos_sub_cos_le 0 (lin v x)
    rw [cos_zero, zero_sub, abs_neg] at h1
    split_ifs <;> simp only [mul_one, mul_zero, sub_self, le_refl]
    exact (le_abs_self _).trans h1
  have hl := div_le_div_of_nonneg_right (Ex_mono hpt) (profile_P h).le
  rw [Ex_sub, sub_div] at hl
  linarith [central_mass h]

end Halfspace.X
