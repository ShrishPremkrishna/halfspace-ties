import Half.HeadTrig

/-! # Bounds for the means of `|cos x| ^ n` -/

namespace Halfspace

open Real MeasureTheory Filter Topology

lemma cos_rpow_add_two {n : ℝ} (hn : 0 < n) (x : ℝ) : |cos x| ^ (n + 2) = |cos x| ^ n * cos x ^ 2 := by
  rw [rpow_add' (abs_nonneg _) (by linarith), rpow_two, sq_abs]

/-- The recurrence. -/
theorem pm_rec {n : ℝ} (hn : 1 < n) : (n + 2) * pm (n + 2) = (n + 1) * pm n := by
  have c1 := cos_rpow_cont (n := n) (by linarith)
  have c2 := cos_rpow_cont (n := n + 2) (by linarith)
  have hd : ∀ x ∈ Set.uIcc 0 π, HasDerivAt (fun x => sin x * (cos x * |cos x| ^ n)) ((n + 2) * |cos x| ^ (n + 2) - (n + 1) * |cos x| ^ n) x := fun x _ => by
    refine ((hasDerivAt_sin x).mul ((hasDerivAt_cos x).mul (hasDerivAt_cos_rpow hn x))).congr_deriv ?_
    have h1 := cos_rpow_sub_two hn x
    have h2 := sin_sq_add_cos_sq x
    rw [cos_rpow_add_two (by linarith)]
    simp only [Pi.mul_apply]
    linear_combination (-n * sin x ^ 2) * h1 - (n + 1) * |cos x| ^ n * h2
  have i1 : IntervalIntegrable (fun x => (n + 2) * |cos x| ^ (n + 2)) volume 0 π := (continuous_const.mul c2).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun x => (n + 1) * |cos x| ^ n) volume 0 π := (continuous_const.mul c1).intervalIntegrable _ _
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (i1.sub i2)
  rw [intervalIntegral.integral_sub i1 i2, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h
  simp only [sin_pi, sin_zero, zero_mul, sub_zero] at h
  unfold pm
  linear_combination (1 / π) * h

lemma pm_two : pm 2 = 1 / 2 := by
  have : ∫ x in (0 : ℝ)..π, |cos x| ^ (2 : ℝ) = π / 2 := by
    simp only [rpow_two, sq_abs]; rw [integral_cos_sq]; simp
  rw [pm, this]; field_simp

lemma pm_three : pm 3 = 4 / (3 * π) := by
  have e : ∀ x, |cos x| ^ (3 : ℝ) = |cos x| ^ 3 := fun x => by exact_mod_cast rpow_natCast |cos x| 3
  have hc : ∀ a b : ℝ, IntervalIntegrable (fun x => |cos x| ^ 3) volume a b := fun a b => (continuous_cos.abs.pow 3).intervalIntegrable _ _
  have hp := pi_pos
  have h1 : ∫ x in (0 : ℝ)..(π / 2), |cos x| ^ 3 = 2 / 3 := by
    rw [intervalIntegral.integral_congr (g := fun x => cos x ^ 3) fun x hx => ?_, integral_cos_pow_three]
    · simp; norm_num
    · rw [Set.uIcc_of_le (by linarith)] at hx
      simp only [abs_of_nonneg (cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [hx.1]) hx.2)]
  have h2 : ∫ x in (π / 2)..π, |cos x| ^ 3 = 2 / 3 := by
    rw [intervalIntegral.integral_congr (g := fun x => -(cos x ^ 3)) fun x hx => ?_, intervalIntegral.integral_neg, integral_cos_pow_three]
    · simp; norm_num
    · rw [Set.uIcc_of_le (by linarith)] at hx
      simp only [abs_of_nonpos (cos_nonpos_of_pi_div_two_le_of_le hx.1 (by linarith [hx.2]))]; ring
  rw [pm]
  simp only [e]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc 0 (π / 2)) (hc _ _), h1, h2]
  field_simp; norm_num

/-- Wallis at integers. -/
lemma pm_wallis (m : ℕ) : ((m : ℝ) + 3) * (pm (m + 2) * pm (m + 3)) = 2 / π := by
  induction m with
  | zero => simp only [Nat.cast_zero, zero_add]; rw [pm_two, pm_three]; field_simp; norm_num
  | succ m ih =>
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have h := pm_rec (n := (m : ℝ) + 2) (by linarith)
    rw [← ih]; push_cast
    rw [show (m : ℝ) + 1 + 2 = m + 3 by ring, show (m : ℝ) + 1 + 3 = m + 2 + 2 by ring]
    linear_combination pm (m + 3) * h

lemma pm_low {t : ℝ} (ht : 1 < t) : 2 / π / (t + 4) ≤ pm t ^ 2 := by
  set m := ⌈t⌉₊
  have h1 : t ≤ m := Nat.le_ceil t
  have h2 : (m : ℝ) < t + 1 := Nat.ceil_lt_add_one (by linarith)
  have a1 : pm (m + 2) ≤ pm t := pm_anti (by linarith) (by linarith)
  have a2 : pm (m + 3) ≤ pm t := pm_anti (by linarith) (by linarith)
  have h0 : 0 ≤ pm t := pm_nonneg
  have h3 := mul_le_mul a1 a2 pm_nonneg h0
  rw [div_le_iff₀ (by linarith), ← pm_wallis m]
  calc _ ≤ ((m : ℝ) + 3) * (pm t * pm t) := by gcongr
    _ ≤ (t + 4) * (pm t * pm t) := mul_le_mul_of_nonneg_right (by linarith) (mul_self_nonneg _)
    _ = _ := by ring

/-- The rational function that bounds `(2 / π) / pm t ^ 2`. -/
noncomputable def Rw (t : ℝ) : ℝ := t + 1 / 2 + 1 / (8 * (t + 1 / 2))

lemma Rw_step {t : ℝ} (ht : 0 < t) : ((t + 1) / (t + 2)) ^ 2 * Rw (t + 2) ≤ Rw t := by
  have e : Rw t - ((t + 1) / (t + 2)) ^ 2 * Rw (t + 2) = 9 / (16 * (t + 1 / 2) * (t + 5 / 2) * (t + 2) ^ 2) := by
    unfold Rw
    rw [show t + 2 + 1 / 2 = t + 5 / 2 by ring]
    field_simp; ring
  have : 0 ≤ 9 / (16 * (t + 1 / 2) * (t + 5 / 2) * (t + 2) ^ 2) := by positivity
  linarith

lemma pm_rec_sq {t : ℝ} (ht : 1 < t) : pm (t + 2) ^ 2 = ((t + 1) / (t + 2)) ^ 2 * pm t ^ 2 := by
  have h := pm_rec ht
  have h2 : pm (t + 2) = (t + 1) / (t + 2) * pm t := by field_simp; linarith
  rw [h2]; ring

theorem Rw_pm {t : ℝ} (ht : 1 < t) : 2 / π ≤ Rw t * pm t ^ 2 := by
  have h1 : ∀ k : ℕ, Rw (t + 2 * k) * pm (t + 2 * k) ^ 2 ≤ Rw t * pm t ^ 2 := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      refine le_trans ?_ ih
      have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      push_cast
      rw [show t + 2 * ((k : ℝ) + 1) = t + 2 * k + 2 by ring, pm_rec_sq (by linarith)]
      have := mul_le_mul_of_nonneg_right (Rw_step (t := t + 2 * k) (by linarith)) (sq_nonneg (pm (t + 2 * k)))
      linarith
  have h2 : ∀ k : ℕ, 2 / π * (1 - 4 / (k + 1)) ≤ Rw t * pm t ^ 2 := fun k => by
    refine le_trans ?_ (h1 k)
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have h3 := pm_low (t := t + 2 * k) (by linarith)
    have hR : t + 2 * k ≤ Rw (t + 2 * k) := by
      have : 0 ≤ 1 / (8 * (t + 2 * k + 1 / 2)) := by positivity
      unfold Rw; linarith
    calc _ ≤ 2 / π * ((t + 2 * k) / (t + 2 * k + 4)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [show (t + 2 * k) / (t + 2 * k + 4) = 1 - 4 / (t + 2 * k + 4) by field_simp; ring]
          gcongr <;> linarith
      _ = (t + 2 * k) * (2 / π / (t + 2 * k + 4)) := by ring
      _ ≤ _ := mul_le_mul hR h3 (by positivity) (le_trans (by linarith) hR)
  have h3 : Tendsto (fun k : ℕ => 2 / π * (1 - 4 / ((k : ℝ) + 1))) atTop (𝓝 (2 / π * (1 - 0))) := by
    refine (tendsto_const_nhds.sub ?_).const_mul _
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 4
    simpa [div_eq_mul_inv] using this
  rw [sub_zero, mul_one] at h3
  exact le_of_tendsto' h3 h2

/-- The numerical inequality. -/
lemma poly_ineq {n : ℝ} (hn : 1.32 ≤ n) : (n + 0.25) * (((n + 1) / (n + 2)) ^ 2 * Rw (n + 2) + 0.0004) ≤ (n + 0.3989) ^ 2 := by
  obtain ⟨y, hy, rfl⟩ : ∃ y, 0 ≤ y ∧ n = y + 1.32 := ⟨n - 1.32, by linarith, by ring⟩
  have h1 : 0 < y + 3.32 := by linarith
  have h2 : 0 < y + 3.82 := by linarith
  have e : (y + 1.32 + 0.3989) ^ 2 - (y + 1.32 + 0.25) * (((y + 1.32 + 1) / (y + 1.32 + 2)) ^ 2 * Rw (y + 1.32 + 2) + 0.0004)
      = (0.01194754972128 + 1.232014825312 * y + 1.4588264166 * y ^ 2 + 0.46739321 * y ^ 3 + 0.0474 * y ^ 4) / ((y + 3.32) ^ 2 * (y + 3.82)) := by
    unfold Rw
    rw [show y + 1.32 + 2 = y + 3.32 by ring, show y + 3.32 + 1 / 2 = y + 3.82 by ring]
    field_simp; ring
  have : 0 ≤ (0.01194754972128 + 1.232014825312 * y + 1.4588264166 * y ^ 2 + 0.46739321 * y ^ 3 + 0.0474 * y ^ 4) / ((y + 3.32) ^ 2 * (y + 3.82)) := by positivity
  linarith

/-- The bound for the smoothed integral. -/
theorem pm_gain {n : ℝ} (hn : 1.32 ≤ n) : k0 * √(n + 1 / 4) * (1 + 0.00008 * n / (n + 1 / 4) ^ 2) ≤ (n + k0 / 2) * pm n := by
  have hk := k0_pos
  have hk2 : 0.3989 ≤ k0 / 2 := by
    have : 0.7978 ≤ k0 := by
      refine le_sqrt_of_sq_le ?_
      rw [le_div_iff₀ pi_pos]; nlinarith [pi_lt_d4]
    linarith
  have hp : 0 ≤ pm n := pm_nonneg
  set A := n + 1 / 4 with hA
  have A0 : 0 < A := by linarith
  set U := ((n + 1) / (n + 2)) ^ 2 * Rw (n + 2) with hU
  have U0 : 0 < U := by unfold Rw at hU; rw [hU]; positivity
  have hU1 : U ≤ 1.5 * A := by
    refine (Rw_step (by linarith)).trans ?_
    have : 1 / (8 * (n + 1 / 2)) ≤ 1 / 8 := by gcongr; linarith
    unfold Rw; linarith
  have h1 : 2 / π ≤ U * pm n ^ 2 := by
    have := Rw_pm (t := n + 2) (by linarith)
    rw [pm_rec_sq (by linarith)] at this
    calc _ ≤ _ := this
      _ = _ := by rw [hU]; ring
  have h2 := poly_ineq hn
  rw [← hU, show n + 0.25 = A by rw [hA]; norm_num] at h2
  set x := 0.00008 * n / A ^ 2 with hx
  have x0 : 0 ≤ x := by positivity
  have hxA : x * A ≤ 0.00008 := by
    rw [hx, show 0.00008 * n / A ^ 2 * A = 0.00008 * (n / A) by field_simp]
    have : n / A ≤ 1 := by rw [div_le_one A0]; linarith
    linarith
  have x1 : x ≤ 1 := by nlinarith
  refine (sq_le_sq₀ (by positivity) (by positivity)).1 ?_
  have h3 : (1 + x) ^ 2 * U ≤ U + 0.0004 := by
    have : x * U ≤ 1.5 * (x * A) := by nlinarith
    nlinarith [mul_nonneg x0 U0.le]
  rw [mul_pow, mul_pow, mul_pow, k0_sq, sq_sqrt A0.le]
  calc _ ≤ U * pm n ^ 2 * A * (1 + x) ^ 2 := by gcongr
    _ = A * ((1 + x) ^ 2 * U) * pm n ^ 2 := by ring
    _ ≤ A * (U + 0.0004) * pm n ^ 2 := by gcongr
    _ ≤ (n + 0.3989) ^ 2 * pm n ^ 2 := by gcongr
    _ ≤ _ := by gcongr

end Halfspace
