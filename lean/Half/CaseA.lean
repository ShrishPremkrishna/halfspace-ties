import Half.Moment

/-! # No resonance: the first moment exceeds the normal one -/

namespace Halfspace

open Real Finset MeasureTheory Filter Topology

variable {n : ℕ}

theorem first_resonance (a : Fin n → ℝ) (ha : ∑ i, a i ^ 2 = 1) {δ t R : ℝ} (hd : ∀ i, |a i| ≤ δ) (ht : 1 / δ ≤ t)
    (hR : 2 * R * δ ≤ 1) (hD : D a t ≤ R) : 1 ≤ t ^ 2 * ∑ i, a i ^ 4 := by
  have hδ : 0 < δ := by
    by_contra h
    have : ∀ i, a i = 0 := fun i => abs_eq_zero.1 (le_antisymm ((hd i).trans (not_lt.1 h)) (abs_nonneg _))
    simp [this] at ha
  have t0 : 0 < t := (by positivity : (0 : ℝ) < 1 / δ).trans_le ht
  have hR0 := (zero_le_D a t).trans hD
  have h2 : 2 * R ≤ t := by rw [← le_div_iff₀ hδ] at hR; exact hR.trans ht
  have h3 : ∀ i, a i ^ 2 - t ^ 2 * a i ^ 4 * (4 / π ^ 2) ≤ dpi (t * a i) ^ 2 / t ^ 2 := fun i => by
    rw [le_div_iff₀ (by positivity)]
    by_cases h : |t * a i| ≤ π / 2
    · rw [dpi_eq h, sq_abs]
      have : 0 ≤ t ^ 2 * a i ^ 4 * (4 / π ^ 2) * t ^ 2 := by positivity
      nlinarith
    · push Not at h
      have h4 := pow_le_pow_left₀ (by positivity) h.le 2
      rw [sq_abs] at h4
      have h5 : 1 ≤ (t * a i) ^ 2 * (4 / π ^ 2) := by
        rw [mul_div_assoc', le_div_iff₀ (by positivity)]; nlinarith
      have h6 : (a i * t) ^ 2 ≤ (a i * t) ^ 2 * ((t * a i) ^ 2 * (4 / π ^ 2)) := le_mul_of_one_le_right (sq_nonneg _) h5
      nlinarith [sq_nonneg (dpi (t * a i))]
  have h4 := sum_le_sum fun i (_ : i ∈ univ) => h3 i
  rw [sum_sub_distrib, ha, ← sum_mul, ← mul_sum, ← sum_div, ← D_sq_eq] at h4
  have h5 : D a t ^ 2 / t ^ 2 ≤ 1 / 4 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith [pow_le_pow_left₀ (zero_le_D a t) hD 2]
  have h6 : (3 : ℝ) / 4 ≤ t ^ 2 * (∑ i, a i ^ 4) * (4 / π ^ 2) := by linarith
  have h7 : (4 : ℝ) / π ^ 2 ≤ 1 / 2 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [pi_gt_three]
  have h8 : 0 ≤ t ^ 2 * ∑ i, a i ^ 4 := mul_nonneg (sq_nonneg _) (sum_nonneg fun i _ => by positivity)
  nlinarith

/-- The far part of the integral, when `D` is large up to the time `M / √β`. -/
theorem tail_far (a : Fin n → ℝ) (ha : ∑ i, a i ^ 2 = 1) {δ : ℝ} (hδ : 0 < δ) (hd : ∀ i, |a i| ≤ δ) (hβ : 0 < ∑ i, a i ^ 4)
    {R M : ℝ} (hR : 0 ≤ R) (hM : 1 ≤ M) (h : ∀ t, 1 / δ ≤ t → √(∑ i, a i ^ 4) * t ≤ M → R ≤ D a t) :
    ∫ t in Set.Ioi (1 / δ), exp (-(D a t) ^ 2 / 2) / t ^ 2
      ≤ δ * exp (-(1 / (8 * δ ^ 2))) + √(π / (1 / 4)) * (∑ i, a i ^ 4) * (8 * exp (-(R ^ 2 / 4)) + 3 / M) := by
  set β := ∑ i, a i ^ 4 with hβd
  set b := √β with hb
  have b0 : 0 < b := sqrt_pos.2 hβ
  have b2 : b ^ 2 = β := sq_sqrt hβ.le
  have T0 : 0 < 1 / δ := by positivity
  have T1 : 0 < 1 / b / 2 := by positivity
  have T2 : 0 < M / b := by positivity
  have hD := continuous_D a
  set g : ℝ → ℝ := fun t => exp (-(1 / 4) * D a t ^ 2) / t ^ 2 with hg
  have ig : ∀ {T : ℝ}, 0 < T → IntegrableOn g (Set.Ioi T) := fun hT => div_sq_integrable_Ioi (by fun_prop) (fun t => by
    rw [abs_of_pos (exp_pos _), exp_le_one_iff]; nlinarith [sq_nonneg (D a t)]) hT
  have i0 : IntegrableOn (fun t => exp (-(D a t) ^ 2 / 2) / t ^ 2) (Set.Ioi (1 / δ)) := div_sq_integrable_Ioi (by fun_prop) (fun t => by
    rw [abs_of_pos (exp_pos _), exp_le_one_iff]; nlinarith [sq_nonneg (D a t)]) T0
  have i1 := (inv_sq_integrable T0).const_mul (exp (-(1 / (8 * δ ^ 2))))
  have i2' : IntegrableOn (fun t => exp (-(R ^ 2 / 4)) * g t) (Set.Ioi (1 / b / 2)) := (ig T1).const_mul _
  have i2 : IntegrableOn (Set.indicator (Set.Ioi (1 / b / 2)) fun t => exp (-(R ^ 2 / 4)) * g t) (Set.Ioi (1 / δ)) :=
    (i2'.integrable_indicator measurableSet_Ioi).integrableOn
  have i3 : IntegrableOn (Set.indicator (Set.Ioi (M / b)) g) (Set.Ioi (1 / δ)) :=
    ((ig T2).integrable_indicator measurableSet_Ioi).integrableOn
  have g0 : ∀ t, 0 ≤ g t := fun t => by positivity
  have key := setIntegral_mono_on i0 ((i1.add i2).add i3) measurableSet_Ioi fun t ht => (by
    have ht' : 1 / δ < t := ht
    have t0 : 0 < t := T0.trans ht'
    simp only [Pi.add_apply]
    have n1 : 0 ≤ exp (-(1 / (8 * δ ^ 2))) * (1 / t ^ 2) := by positivity
    have n2 : 0 ≤ Set.indicator (Set.Ioi (1 / b / 2)) (fun t => exp (-(R ^ 2 / 4)) * g t) t := Set.indicator_nonneg (fun t _ => mul_nonneg (exp_pos _).le (g0 t)) t
    have n3 : 0 ≤ Set.indicator (Set.Ioi (M / b)) g t := Set.indicator_nonneg (fun t _ => g0 t) t
    by_cases c3 : M / b < t
    · rw [Set.indicator_of_mem (Set.mem_Ioi.2 c3)] at n3 ⊢
      have : exp (-(D a t) ^ 2 / 2) / t ^ 2 ≤ g t := div_le_div_of_nonneg_right (exp_le_exp.2 (by nlinarith [sq_nonneg (D a t)])) (sq_nonneg _)
      linarith
    push Not at c3
    by_cases c2 : 1 / b / 2 < t
    · rw [Set.indicator_of_mem (Set.mem_Ioi.2 c2)] at n2 ⊢
      have h1 := h t ht'.le (by rw [le_div_iff₀ b0] at c3; linarith)
      have : exp (-(D a t) ^ 2 / 2) / t ^ 2 ≤ exp (-(R ^ 2 / 4)) * g t := by
        rw [hg, mul_div_assoc', ← exp_add]
        exact div_le_div_of_nonneg_right (exp_le_exp.2 (by nlinarith [pow_le_pow_left₀ hR h1 2])) (sq_nonneg _)
      linarith
    · push Not at c2
      have h1 : 1 / (2 * δ) < D a t := by
        by_contra hc
        push Not at hc
        have := first_resonance a ha hd ht'.le (by field_simp; norm_num) hc
        rw [← hβd, ← b2, ← mul_pow] at this
        have h2 : t * b ≤ 1 / 2 := by
          calc _ ≤ 1 / b / 2 * b := mul_le_mul_of_nonneg_right c2 b0.le
            _ = _ := by field_simp
        nlinarith [mul_pos t0 b0]
      have : exp (-(D a t) ^ 2 / 2) / t ^ 2 ≤ exp (-(1 / (8 * δ ^ 2))) * (1 / t ^ 2) := by
        rw [mul_one_div]
        refine div_le_div_of_nonneg_right (exp_le_exp.2 ?_) (sq_nonneg _)
        have h3 := pow_le_pow_left₀ (by positivity) h1.le 2
        have e : 1 / (8 * δ ^ 2) = (1 / (2 * δ)) ^ 2 / 2 := by field_simp; norm_num
        rw [e]; linarith
      linarith)
  refine key.trans ?_
  have h1 : ∫ t in Set.Ioi (1 / δ), Set.indicator (Set.Ioi (1 / b / 2)) (fun t => exp (-(R ^ 2 / 4)) * g t) t ≤ exp (-(R ^ 2 / 4)) * ∫ t in Set.Ioi (1 / b / 2), g t := by
    rw [setIntegral_indicator measurableSet_Ioi, ← integral_const_mul]
    exact setIntegral_mono_set ((ig T1).const_mul _) (Eventually.of_forall fun t => mul_nonneg (exp_pos _).le (g0 t)) (Eventually.of_forall fun t ht => ht.2)
  have h2 : ∫ t in Set.Ioi (1 / δ), Set.indicator (Set.Ioi (M / b)) g t ≤ ∫ t in Set.Ioi (M / b), g t := by
    rw [setIntegral_indicator measurableSet_Ioi]
    exact setIntegral_mono_set (ig T2) (Eventually.of_forall g0) (Eventually.of_forall fun t ht => ht.2)
  have h3 := tail_D a ha (show (0 : ℝ) < 1 / 4 by norm_num) T1
  have h4 := tail_D a ha (show (0 : ℝ) < 1 / 4 by norm_num) T2
  set K := √(π / (1 / 4)) with hK
  have K0 : 0 ≤ K := sqrt_nonneg _
  have e3 : 1 / (1 / b / 2) ^ 2 + 2 * b / (1 / b / 2) = 8 * β := by rw [← b2]; field_simp; norm_num
  have e4 : 1 / (M / b) ^ 2 + 2 * b / (M / b) ≤ β * (3 / M) := by
    have e : 1 / (M / b) ^ 2 + 2 * b / (M / b) = β * (1 / M ^ 2 + 2 / M) := by rw [← b2]; field_simp
    rw [e]
    have : 1 / M ^ 2 ≤ 1 / M := one_div_le_one_div_of_le (by linarith) (by nlinarith)
    have e5 : 3 / M = 1 / M + 2 / M := by ring
    rw [e5]; exact mul_le_mul_of_nonneg_left (by linarith) hβ.le
  rw [← hβd, ← hb, e3] at h3
  rw [← hβd, ← hb] at h4
  have h4' := h4.trans (mul_le_mul_of_nonneg_left e4 K0)
  rw [integral_add' (i1.add i2) i3, integral_add' i1 i2, integral_const_mul, inv_sq_int T0, one_div_one_div]
  have h5 := mul_le_mul_of_nonneg_left h3 (exp_pos (-(R ^ 2 / 4))).le
  have e6 : K * β * (8 * exp (-(R ^ 2 / 4)) + 3 / M) = exp (-(R ^ 2 / 4)) * (K * (8 * β)) + K * (β * (3 / M)) := by ring
  rw [e6, mul_comm δ]
  linarith

/-- The largest entry of a unit vector. -/
theorem exists_max (a : Fin n → ℝ) (ha : ∑ i, a i ^ 2 = 1) :
    ∃ δ, 0 < δ ∧ (∀ i, |a i| ≤ δ) ∧ (∃ i, |a i| = δ) ∧ δ ^ 4 ≤ ∑ i, a i ^ 4 ∧ ∑ i, a i ^ 4 ≤ δ ^ 2 := by
  have hne : (univ : Finset (Fin n)).Nonempty := by
    by_contra h; rw [not_nonempty_iff_eq_empty] at h; rw [h, sum_empty] at ha; norm_num at ha
  obtain ⟨i, -, hi⟩ := exists_max_image univ (fun i => |a i|) hne
  have hi' : ∀ j, |a j| ≤ |a i| := fun j => hi j (mem_univ j)
  refine ⟨|a i|, ?_, hi', ⟨i, rfl⟩, ?_, ?_⟩
  · by_contra h
    have : ∀ j, a j = 0 := fun j => abs_eq_zero.1 (le_antisymm ((hi' j).trans (not_lt.1 h)) (abs_nonneg _))
    simp [this] at ha
  · rw [← abs_pow, abs_of_nonneg (by positivity)]
    exact single_le_sum (f := fun i => a i ^ 4) (fun _ _ => by positivity) (mem_univ i)
  · calc _ ≤ ∑ j, |a i| ^ 2 * a j ^ 2 := sum_le_sum fun j _ => by
          have := pow_le_pow_left₀ (abs_nonneg _) (hi' j) 2
          rw [sq_abs (a j)] at this
          nlinarith [sq_nonneg (a j)]
      _ = _ := by rw [← mul_sum, ha, mul_one]

theorem case_A (n : ℕ → ℕ) (a : ∀ m, Fin (n m) → ℝ) (h1 : ∀ m, ∑ i, a m i ^ 2 = 1) (δ : ℕ → ℝ) (d0 : ∀ m, 0 < δ m)
    (hd : ∀ m i, |a m i| ≤ δ m) (d4 : ∀ m, δ m ^ 4 ≤ ∑ i, a m i ^ 4) (d2 : ∀ m, ∑ i, a m i ^ 4 ≤ δ m ^ 2) (hδ : Tendsto δ atTop (𝓝 0))
    (hA : ∀ R M : ℝ, ∀ᶠ m in atTop, ∀ t, 1 / δ m ≤ t → √(∑ i, a m i ^ 4) * t ≤ M → R ≤ D (a m) t) :
    ∀ ε > 0, ∀ᶠ m in atTop, k0 * (1 + (1 / 12 - ε) * ∑ i, a m i ^ 4) ≤ Ex fun x => |lin (a m) x| := by
  intro ε hε
  set A6 := ∫ t in Set.Ioi 0, t ^ 6 * exp (-t ^ 2 / 2) with hA6
  have A0 : 0 ≤ A6 := setIntegral_nonneg measurableSet_Ioi fun t _ => by positivity
  set K := √(π / (1 / 4)) with hK
  have K0 : 0 < K := sqrt_pos.2 (by positivity)
  have k0' := k0_pos
  set c := k0 * ε * (π / 2) / 5 with hc
  have c0 : 0 < c := by positivity
  obtain ⟨R, R0, hR⟩ : ∃ R : ℝ, 0 ≤ R ∧ K * (8 * exp (-(R ^ 2 / 4))) ≤ c := by
    refine ⟨32 * K / c, by positivity, ?_⟩
    set y := 32 * K / c with hy
    have y0 : 0 < y := by positivity
    have h2 := add_one_le_exp (y ^ 2 / 4)
    have h3 : y / 4 ≤ exp (y ^ 2 / 4) := by nlinarith [sq_nonneg (y - 1)]
    have h4 : K * 8 = c * (y / 4) := by rw [hy]; field_simp; norm_num
    rw [exp_neg, ← mul_assoc, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _), h4]
    exact mul_le_mul_of_nonneg_left h3 c0.le
  obtain ⟨M, M1, hM⟩ : ∃ M : ℝ, 1 ≤ M ∧ K * (3 / M) ≤ c := by
    refine ⟨max 1 (3 * K / c), le_max_left _ _, ?_⟩
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    have := le_max_right 1 (3 * K / c)
    rw [div_le_iff₀ c0] at this; linarith
  have hsmall := hδ.eventually_le_const (show 0 < min (min 1 c) (min (c / 128) (c / (A6 + 1))) by positivity)
  filter_upwards [hA R M, hsmall] with m hm hs
  have s1 : δ m ≤ 1 := hs.trans ((min_le_left _ _).trans (min_le_left _ _))
  have s2 : δ m ≤ c := hs.trans ((min_le_left _ _).trans (min_le_right _ _))
  have s3 : δ m ≤ c / 128 := hs.trans ((min_le_right _ _).trans (min_le_left _ _))
  have s4 : δ m ≤ c / (A6 + 1) := hs.trans ((min_le_right _ _).trans (min_le_right _ _))
  have dp := d0 m
  set β := ∑ i, a m i ^ 4 with hβ
  have β0 : 0 < β := (by positivity : 0 < δ m ^ 4).trans_le (d4 m)
  have t1 := low_moment (a m) (h1 m) dp (hd m)
  have t2 := tail_far (a m) (h1 m) dp (hd m) β0 R0 M1 hm
  rw [← hβ, ← hA6] at t1
  rw [← hβ, ← hK] at t2
  refine le_trans ?_ t1
  have u1 : β ^ 2 / 288 * A6 ≤ c * β := by
    rw [le_div_iff₀ (by positivity)] at s4
    have h3 : β ≤ δ m := (d2 m).trans (by nlinarith)
    have h4 : β * A6 ≤ c := by nlinarith
    have h5 : β * (β * A6) ≤ β * c := mul_le_mul_of_nonneg_left h4 β0.le
    have h6 : 0 ≤ β * (β * A6) := by positivity
    calc _ = β * (β * A6) / 288 := by ring
      _ ≤ _ := by linarith
  have u2 : β * δ m ≤ c * β := by rw [mul_comm c]; exact mul_le_mul_of_nonneg_left s2 β0.le
  have u3 : δ m * exp (-(1 / (8 * δ m ^ 2))) ≤ c * β := by
    have h3 := exp_ge_sq (show 0 ≤ 1 / (8 * δ m ^ 2) by positivity)
    have h4 : exp (-(1 / (8 * δ m ^ 2))) ≤ 128 * δ m ^ 4 := by
      rw [exp_neg, inv_le_comm₀ (exp_pos _) (by positivity)]
      refine le_trans (le_of_eq ?_) h3
      field_simp; norm_num
    calc _ ≤ c / 128 * (128 * δ m ^ 4) := mul_le_mul s3 h4 (exp_pos _).le (by positivity)
      _ = c * δ m ^ 4 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (d4 m) c0.le
  have u4 : K * β * (8 * exp (-(R ^ 2 / 4)) + 3 / M) ≤ 2 * (c * β) := by
    have := mul_le_mul_of_nonneg_right (add_le_add hR hM) β0.le
    calc _ = (K * (8 * exp (-(R ^ 2 / 4))) + K * (3 / M)) * β := by ring
      _ ≤ _ := this
      _ = _ := by ring
  have u5 := mul_le_mul_of_nonneg_left (show β ^ 2 / 288 * A6 + β * δ m + ∫ t in Set.Ioi (1 / δ m), exp (-(D (a m) t) ^ 2 / 2) / t ^ 2 ≤ 5 * (c * β) by linarith)
    (show 0 ≤ 2 / π by positivity)
  have u6 : 2 / π * (5 * (c * β)) = k0 * (ε * β) := by rw [hc]; field_simp
  rw [u6] at u5
  linarith

end Halfspace
