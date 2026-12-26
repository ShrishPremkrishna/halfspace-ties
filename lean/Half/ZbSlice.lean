import Half.ZbFirst

/-! # A cosine test for the zero level -/

namespace Halfspace.Z
open Real Finset Filter MeasureTheory X
variable {n : ℕ} {k : Fin n → ℤ} {d a e : ℝ}

lemma cos_slope (u : ℝ) : 1 - cos u ≤ 0.75 * |u| := by
  rw [← cos_abs u]
  set x := |u|
  have hx : 0 ≤ x := abs_nonneg _
  rcases le_total (8 / 3) x with hu | hu
  · linarith [neg_one_le_cos x]
  have h1 : 0 ≤ 88.704 + 12.72 * x - 4.8 * x ^ 2 - x ^ 3 := by
    linarith [pow_le_pow_left₀ hx hu 2, pow_le_pow_left₀ hx hu 3]
  have h2 : 0 ≤ 540 - 360 * x + 30 * x ^ 3 - x ^ 5 := by
    linarith [mul_nonneg (sq_nonneg (x - 2.4)) h1]
  linarith [mul_nonneg hx h2, cos_lower6 x]

lemma Band.central_near (h : Band k 0 d a e) (v : Fin n → ℝ) (hv : dot v v = 1)
    (hk : dot (kr k) v = 0) {u : ℝ} (hu : |u| ≤ 15 * z k) :
    slF (kr k) v 0 0 u ≤ 0.607 * exp (-(N k / 2) * u ^ 2) := by
  have h1 (i) : |u * kr k i + v i| ≤ π / 2 := by
    have hki : 0 ≤ kr k i := by unfold kr; exact_mod_cast h.nn i
    have hvi : |v i| ≤ 1 := by
      apply le_of_sq_le_sq _ zero_le_one
      rw [sq_abs, one_pow, ← hv]
      exact sq_le_dot v i
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg hki]
    linarith [mul_le_mul_of_nonneg_right hu hki, h.bound i, h.d_le, pi_gt_d2]
  have h2 : ∑ i, (u * kr k i + v i) ^ 2 = u ^ 2 * N k + 2 * u * dot (kr k) v + 1 := by
    change (∑ i, ((u • kr k + v) i) ^ 2) = _
    rw [← dot_self_eq, dot_add_self, dot_smul_left, dot_smul_right, dot_smul_left,
      dot_self_eq (kr k), hv, N]
    ring
  have h3 : |u * dot (kr k) v| ≤ 0.0001 := by rw [hk]; norm_num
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

lemma Band.central_far (h : Band k 0 d a e) {u : ℝ} (hu : 15 * z k ≤ |u|) (hu' : |u| ≤ a) :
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

lemma Band.central_point (h : Band k 0 d a e) (v : Fin n → ℝ) (hv : dot v v = 1)
    (hk : dot (kr k) v = 0) {u : ℝ} (hu : |u| ≤ a) :
    slF (kr k) v 0 0 u ≤ 0.607 * exp (-(N k / 2) * u ^ 2) +
      0.00005 * exp (-(1 / 8) * D (kr k) u ^ 2) := by
  rcases le_total |u| (15 * z k) with h1 | h1
  · exact (h.central_near v hv hk h1).trans (le_add_of_nonneg_right (by positivity))
  have h2 := h.central_far h1 hu
  have h3 : exp (1 / 2 - D (kr k) u ^ 2 / 8) ≤ 0.00005 :=
    (exp_small 10 (by push_cast; nlinarith)).trans (by norm_num)
  refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
  refine (le_abs_self _).trans ((slF_le _ _ _ _ _).trans ?_)
  rw [hv]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h3 (exp_pos _).le)
  rw [← exp_add, ← exp_add]
  exact le_of_eq (by congr 1; ring)

lemma Band.central_period (h : Band k 0 d a e) :
    √(N k) * (∫ u in Set.Ioc 0 a, exp (-(1 / 8) * D (kr k) u ^ 2)) ≤ 20 := by
  have hn := h.pos
  have hk : k ≠ 0 := by
    intro e
    simp [N, kr, e] at hn
  have hh := holder_period k hk (by norm_num : (0 : ℝ) < 1 / 8)
  rw [intervalIntegral.integral_of_le pi_pos.le] at hh
  have hi := (exp_D_cont (kr k) (1 / 8)).integrableOn_Ioc (a := 0) (b := π) (μ := volume)
  have hm := setIntegral_mono_set hi (Eventually.of_forall (fun u => (exp_pos _).le))
    (Eventually.of_forall (Set.Ioc_subset_Ioc_right (by linarith [pi_pos, h.end_le] : a ≤ π)))
  refine (mul_le_mul_of_nonneg_left (hm.trans hh) (sqrt_nonneg (N k))).trans ?_
  change √(N k) * (√(π * (∑ i, kr k i ^ 4) / (1 / 8)) / N k) ≤ 20
  rw [← mul_div_assoc, div_le_iff₀ hn, ← sqrt_mul hn.le, sqrt_le_left (by positivity)]
  have h1 := mul_le_mul pi_lt_d2.le (h.four) (by positivity) (by norm_num)
  linarith [mul_le_mul_of_nonneg_left h1 hn.le, sq_nonneg (N k)]

lemma Band.central_integral (h : Band k 0 d a e) (v : Fin n → ℝ) (hv : dot v v = 1)
    (hk : dot (kr k) v = 0) :
    √(N k) * (∫ u in Set.Ioc 0 a, slF (kr k) v 0 0 u + slF (kr k) v 0 0 (-u)) ≤
      2 * 0.608 * √(π / 2) := by
  have hp := h.pos
  set I := Set.Ioc (0 : ℝ) a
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
    have h1 := h.central_point v hv hk (show |u| ≤ a by rw [abs_of_pos hu.1]; exact hu.2)
    have h2 := h.central_point v hv hk (show |-u| ≤ a by rw [abs_neg, abs_of_pos hu.1]; exact hu.2)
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
  have hrl : √(N k) * (∫ u in I, R u) ≤ 20 := h.central_period
  linarith [mul_le_mul_of_nonneg_left hsum (sqrt_nonneg (N k)), root_lo]

lemma Band.slice_formula (h : Band k 0 d a e) (v : Fin n → ℝ) :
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

lemma Band.mass (h : Band k 0 d a e) (he : e = 0 ∨ e = 1) :
    0.9999 - 0.0099 * e ≤ E k 0 (fun _ => 1) := by
  have hh := h.slice_formula 0
  have h1 (u : ℝ) : slF (kr k) 0 0 0 u = psi (kr k) u := by simp [slF_eq, psi]
  have h2 (u : ℝ) : psi (kr k) (-u) = psi (kr k) u := by simp [psi]
  simp only [lin_zero, cos_zero, one_mul, h1, h2, ← two_mul, integral_const_mul] at hh
  obtain ⟨-, hb⟩ := h.concentration (fun _ => 1 / 2) (1 / 2) (by norm_num) (by fun_prop)
    (fun u _ => by rw [sub_self, abs_zero]; positivity)
  rw [integral_mul_const] at hb
  simp only [E, level, one_mul, Int.cast_zero]
  rw [hh, le_div_iff₀ (by positivity)]
  rcases he with rfl | rfl <;> linarith [(abs_le.mp hb).1, root_lo]

lemma Band.slice_cost (h : Band k 0 d a e) (v : Fin n → ℝ) (hv : dot v v = 1)
    (hk : dot (kr k) v = 0) (he : e = 0 ∨ e = 1) :
    E k 0 (fun x => cos (lin v x)) ≤ 0.608 + 0.097 * e := by
  have hf := slF_cont (kr k) v 0 0
  have hi : IntegrableOn (fun u => slF (kr k) v 0 0 u + slF (kr k) v 0 0 (-u))
      (Set.Ioc 0 (π / 2)) := (hf.add (hf.comp continuous_neg)).integrableOn_Ioc
  have ha : 0 ≤ a := by linarith [h.start, pi_pos]
  have hu := setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
    (hi.mono_set (Set.Ioc_subset_Ioc_right h.end_le))
    (hi.mono_set (Set.Ioc_subset_Ioc_left ha))
  rw [Set.Ioc_union_Ioc_eq_Ioc ha h.end_le] at hu
  have hneg : dot (-v) (-v) = 1 := by simpa [dot] using hv
  have hf' (u : ℝ) : slF (kr k) v 0 0 (-u) = slF (kr k) (-v) 0 0 u := by
    simp only [slF_eq, Pi.neg_apply, neg_mul, zero_mul, sub_zero, cos_zero, one_mul]
    exact prod_congr rfl fun i _ => by rw [show -(u * kr k i) + v i = -(u * kr k i + -v i) by ring, cos_neg]
  have h1 := h.shift (-v) hneg
  simp only [← hf'] at h1
  have h2 := h.shift v hv
  have h3 := h.central_integral v hv hk
  have hj := hf.integrableOn_Ioc (a := a) (b := π / 2) (μ := volume)
  have hl : IntegrableOn (fun u => slF (kr k) v 0 0 (-u)) (Set.Ioc a (π / 2)) := (hf.comp continuous_neg).integrableOn_Ioc (a := a) (b := π / 2) (μ := volume)
  have h4 := mul_le_mul_of_nonneg_left
    ((le_abs_self _).trans (abs_integral_le_integral_abs (f := slF (kr k) v 0 0)
      (μ := volume.restrict (Set.Ioc a (π / 2))))) (sqrt_nonneg (N k))
  have h5 := mul_le_mul_of_nonneg_left
    ((le_abs_self _).trans (abs_integral_le_integral_abs (f := fun u => slF (kr k) v 0 0 (-u))
      (μ := volume.restrict (Set.Ioc a (π / 2))))) (sqrt_nonneg (N k))
  simp only [E, level, Int.cast_zero]
  rw [h.slice_formula, hu, integral_add hj hl, div_le_iff₀ (by positivity)]
  rcases he with rfl | rfl <;> linarith [root_lo]

lemma Band.tie (h : Band k 0 d a e) (he : e = 0 ∨ e = 1) (v : Fin n → ℝ)
    (hv : dot v v = 1) (hk : dot (kr k) v = 0) :
    0.50 - 0.16 * e ≤ E k 0 (fun x => |lin v x|) := by
  have hb := E_mono (j := 0) h.pos (fun x => cos_slope (lin v x))
  rw [E_sub, E_mul] at hb
  have hc := h.slice_cost v hv hk he
  have hm := h.mass he
  rcases he with rfl | rfl <;> linarith

end Halfspace.Z
