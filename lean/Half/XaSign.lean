import Half.XaConcentration

/-! # The sign correlation, including unrestricted unit directions -/

namespace Halfspace.X
open Real Finset MeasureTheory Filter
variable {n : ℕ} {k : Fin n → ℤ} {p : Fin 2} {d q : ℝ}

lemma sign_exp {x : ℝ} (hx : 9.5 ≤ x) :
    exp (π ^ 2 / 8) * exp (-(1 / 2) * x ^ 2) * x ≤
      1 / 10 ^ 11 * exp (-(1 / 8) * x ^ 2) := by
  have h1 : x ≤ exp (x ^ 2 / 16) := by
    have hh : 4 ≤ x ^ 2 / 16 := by nlinarith
    have he := quadratic_le_exp_of_nonneg (show 0 ≤ x ^ 2 / 16 by positivity)
    nlinarith [sq_nonneg (x ^ 2 / 16 - 4)]
  have h2 : exp (π ^ 2 / 8 - 5 / 16 * x ^ 2) ≤ 1 / 10 ^ 11 :=
    (exp_small 26 (by push_cast; nlinarith [pi_lt_d2, pi_pos])).trans (by norm_num)
  refine (mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ exp (π ^ 2 / 8) * exp (-(1 / 2) * x ^ 2))).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h2 (exp_pos _).le)
  rw [← exp_add, ← exp_add, ← exp_add]
  exact le_of_eq (by congr 1; ring)

lemma sign_bound {n : ℕ} (k v : Fin n → ℝ) (hv : dot v v ≤ 1) (u : ℝ) (hu : 9.5 ≤ D k u) :
    |sQ k v u| ≤ 1 / 10 ^ 11 * exp (-(1 / 8) * D k u ^ 2) := by
  have h1 : ∀ i, |v i * (sin (u * k i) * ∏ l ∈ univ.erase i, cos (u * k l))| ≤ exp (π ^ 2 / 8) * exp (-(1 / 2) * D k u ^ 2) * (|v i| * dpi (u * k i)) := fun i => by
    have a1 : ∏ l ∈ univ.erase i, |cos (u * k l)| ≤ exp (π ^ 2 / 8) * exp (-(1 / 2) * D k u ^ 2) := by
      calc _ ≤ ∏ l ∈ univ.erase i, exp (-(dpi (u * k l)) ^ 2 / 2) :=
            Finset.prod_le_prod₀ (fun l _ => abs_nonneg _) fun l _ => abs_cos_le _
        _ = exp (dpi (u * k i) ^ 2 / 2) * exp (-(1 / 2) * D k u ^ 2) := by
            rw [← exp_sum, ← exp_add, D_sq, ← add_sum_erase univ _ (mem_univ i), mul_add, mul_sum]
            congr 1
            rw [← add_assoc, show dpi (u * k i) ^ 2 / 2 + -(1 / 2) * dpi (u * k i) ^ 2 = 0 by ring, zero_add]
            exact sum_congr rfl fun l _ => by ring
        _ ≤ _ := by
            refine mul_le_mul_of_nonneg_right (exp_le_exp.2 ?_) (exp_pos _).le
            have := pow_le_pow_left₀ (dpi_nonneg (u * k i)) (dpi_le (u * k i)) 2
            linarith
    rw [abs_mul, abs_mul, abs_prod]
    calc _ ≤ |v i| * (dpi (u * k i) * (exp (π ^ 2 / 8) * exp (-(1 / 2) * D k u ^ 2))) := by
          gcongr
          · exact dpi_nonneg _
          · exact abs_sin_le_dpi _
      _ = _ := by ring
  have h2 : ∑ i, |v i| * dpi (u * k i) ≤ D k u := by
    refine le_of_sq_le_sq ?_ (D_nonneg _ _)
    calc _ ≤ (∑ i, |v i| ^ 2) * ∑ i, dpi (u * k i) ^ 2 := sum_mul_sq_le_sq_mul_sq _ _ _
      _ ≤ 1 * ∑ i, dpi (u * k i) ^ 2 := by
          gcongr
          simp only [sq_abs]; rw [← dot_self_eq]; exact hv
      _ = _ := by rw [one_mul, D_sq]
  rw [sQ_eq]
  calc _ ≤ ∑ i, exp (π ^ 2 / 8) * exp (-(1 / 2) * D k u ^ 2) * (|v i| * dpi (u * k i)) :=
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => h1 i)
    _ = exp (π ^ 2 / 8) * exp (-(1 / 2) * D k u ^ 2) * ∑ i, |v i| * dpi (u * k i) := by rw [mul_sum]
    _ ≤ exp (π ^ 2 / 8) * exp (-(1 / 2) * D k u ^ 2) * D k u := by gcongr
    _ ≤ _ := sign_exp hu

lemma sign_far (hq : Peak k q) (h : Profile k p d) (v : Fin n → ℝ) (hv : dot v v ≤ 1)
    (j : ℤ) (hi : IntegrableOn (fun u => sQ (kr k) v u * gS j u) (Set.Ioc (1 / q) (π / 2))) :
    √(N k) * |∫ u in Set.Ioc (1 / q) (π / 2), sQ (kr k) v u * gS j u| ≤ 1 / 10 ^ 8 := by
  have hq0 := hq.pos
  have ha : 0 < 1 / q := by positivity
  have hj := (far_int (kr k) (1 / 8) ha (π / 2)).const_mul (4 / 10 ^ 11)
  have hh := abs_integral_le_integral_abs.trans (setIntegral_mono_on hi.abs hj measurableSet_Ioc fun u hu => by
    have hu0 := ha.trans hu.1
    have b1 := (gS_bounds j ⟨hu0, hu.2⟩).1
    have b2 : 2 / u ≤ 4 / u ^ 2 := by
      rw [div_le_div_iff₀ hu0 (by positivity)]
      nlinarith [hu.2, pi_lt_four]
    rw [abs_mul]
    calc _ ≤ 1 / 10 ^ 11 * exp (-(1 / 8) * D (kr k) u ^ 2) * (4 / u ^ 2) :=
            mul_le_mul (sign_bound _ _ hv _ (hq.gap h hu)) (b1.trans b2) (abs_nonneg _) (by positivity)
      _ = _ := by ring)
  rw [integral_const_mul] at hh
  linarith [mul_le_mul_of_nonneg_left hh (sqrt_nonneg (N k)), peak_tail hq h]

/-- A sixth moment here allows the inner product with the integer vector to be large. -/
lemma gauss_six_tail {N q : ℝ} (hN : 0 < N) (hq : 0 < q) :
    ∫ u in Set.Ioi (1 / q), exp (-(N / 2) * u ^ 2) ≤
      q ^ 6 * ∫ u in Set.Ioi 0, u ^ 6 * exp (-(N / 2) * u ^ 2) := by
  have hs : Set.Ioi (1 / q) ⊆ Set.Ioi 0 := Set.Ioi_subset_Ioi (by positivity)
  have hi := (integrable_exp_neg_mul_sq (by positivity : 0 < N / 2)).integrableOn (s := Set.Ioi (1 / q))
  have hj : IntegrableOn (fun u => q ^ 6 * (u ^ 6 * exp (-(N / 2) * u ^ 2))) (Set.Ioi 0) :=
    (gm_int hN 6).const_mul _
  rw [← integral_const_mul]
  refine (setIntegral_mono_on hi (hj.mono_set hs) measurableSet_Ioi fun u hu => ?_).trans
    (setIntegral_mono_set hj (Eventually.of_forall fun _ => by positivity) (Eventually.of_forall hs))
  rw [← mul_assoc, ← mul_pow]
  have h1 : 1 ≤ q * u := by rw [mul_comm]; exact (div_le_iff₀ hq).mp (le_of_lt hu)
  exact le_mul_of_one_le_left (exp_pos _).le (one_le_pow₀ h1)

lemma sign_near {n : ℕ} (k v : Fin n → ℝ) (p : ℤ) (hv : dot v v ≤ 1) {N B q : ℝ} (hN : 0 < N) (hB : 0 < B) (h2 : ∑ i, k i ^ 2 = N)
    (h4 : ∑ i, k i ^ 4 ≤ B * N) (hq0 : 0 < q) (hq1 : 1 ≤ q) (hk : ∀ i, |k i| ≤ q) (hi : IntegrableOn (fun u => sQ k v u * gS p u) (Set.Ioc 0 (1 / q))) :
    |√N * (∫ u in Set.Ioc 0 (1 / q), sQ k v u * gS p u) - √(π / 2) * dot v k|
      ≤ √(π / 2) * (2 * (q * √(B * N) / N) + |dot v k| * ((1 + B / 2) / N) + |dot v k| * (15 * q ^ 6 / N ^ 3)) := by
  have hs := sqrt_pos.2 hN
  have ha0 : 0 < 1 / q := by positivity
  have ha1 : 1 / q ≤ 1 := by rw [div_le_one hq0]; exact hq1
  have hsa : Set.Ioc 0 (1 / q) ⊆ Set.Ioi 0 := fun u hu => hu.1
  set κ := dot v k with hκ
  set R := √(B * N) with hR
  have hR2 : R ^ 2 = B * N := sq_sqrt (by positivity)
  set G : ℝ → ℝ := fun u => exp (-(N / 2) * u ^ 2) with hG
  have hGi : IntegrableOn G (Set.Ioi 0) := (integrable_exp_neg_mul_sq (by positivity)).integrableOn
  have i2 : IntegrableOn (fun u => u ^ 2 * G u) (Set.Ioi 0) := gm_int hN 2
  have i4 : IntegrableOn (fun u => u ^ 4 * G u) (Set.Ioi 0) := gm_int hN 4
  have hpt : ∀ u ∈ Set.Ioc 0 (1 / q), |sQ k v u * gS p u - κ * G u| ≤ (2 * (q * R) + |κ|) * (u ^ 2 * G u) + |κ| * (B * N / 6) * (u ^ 4 * G u) := fun u hu => by
    have hu0 := hu.1
    have hu' : u ∈ Set.Ioc 0 (π / 2) := ⟨hu0, by linarith [hu.2, pi_gt_three]⟩
    have hu1 : ∀ i, |u * k i| ≤ 1 := fun i => by
      rw [abs_mul, abs_of_pos hu0]
      calc _ ≤ 1 / q * q := mul_le_mul hu.2 (hk i) (abs_nonneg _) ha0.le
        _ = 1 := by field_simp
    obtain ⟨e, he, he'⟩ := sQ_near k v hv hu0 hu1 hk hq0.le (h4.trans hR2.ge) (sqrt_nonneg _)
    obtain ⟨b1, b2⟩ := gS_bounds p hu'
    have c1 := near_diff_le k h2 rfl hu1
    have c2 := near_le k h2 rfl hu1
    have hGp : 0 < G u := exp_pos _
    have c0 : 0 ≤ psi k u := Finset.prod_nonneg fun i _ => by
      have := abs_le.1 (hu1 i)
      exact cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [pi_gt_three]) (by linarith [pi_gt_three])
    have c3 : |psi k u| ≤ G u := by
      rw [abs_of_nonneg c0]
      refine c2.trans (mul_le_of_le_one_right hGp.le (exp_le_one_iff.2 ?_))
      have : 0 ≤ (∑ i, k i ^ 4) * u ^ 4 / 12 := by positivity
      linarith
    have c4 : |psi k u - G u| ≤ G u * (B * N * u ^ 4 / 6) := c1.trans (by gcongr)
    have e1 : sQ k v u * gS p u - κ * G u = psi k u * (e * gS p u) + κ * (psi k u * (u * gS p u - 1) + (psi k u - G u)) := by
      rw [he]; ring
    have d1 : |e * gS p u| ≤ 2 * (q * R) * u ^ 2 := by
      rw [abs_mul]
      calc _ ≤ u ^ 3 * (q * R) * (2 / u) := by gcongr
        _ = _ := by field_simp
    rw [e1]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul κ]
    have c5 : |psi k u * (u * gS p u - 1) + (psi k u - G u)| ≤ G u * u ^ 2 + G u * (B * N * u ^ 4 / 6) := by
      refine (abs_add_le _ _).trans (add_le_add ?_ c4)
      rw [abs_mul]; gcongr
    calc _ ≤ G u * (2 * (q * R) * u ^ 2) + |κ| * (G u * u ^ 2 + G u * (B * N * u ^ 4 / 6)) := by gcongr
      _ = _ := by ring
  have j2 := (i2.mono_set hsa).const_mul (2 * (q * R) + |κ|)
  have j4 := (i4.mono_set hsa).const_mul (|κ| * (B * N / 6))
  have jG := (hGi.mono_set hsa).const_mul κ
  have mono : ∀ (f : ℝ → ℝ), IntegrableOn f (Set.Ioi 0) → (∀ u, 0 ≤ f u) → ∫ u in Set.Ioc 0 (1 / q), f u ≤ ∫ u in Set.Ioi 0, f u := fun f hf h0 =>
    setIntegral_mono_set hf (Eventually.of_forall h0) (Eventually.of_forall hsa)
  have E1 : |(∫ u in Set.Ioc 0 (1 / q), sQ k v u * gS p u) - κ * ∫ u in Set.Ioc 0 (1 / q), G u|
      ≤ (2 * (q * R) + |κ|) * (∫ u in Set.Ioi 0, u ^ 2 * G u) + |κ| * (B * N / 6) * ∫ u in Set.Ioi 0, u ^ 4 * G u := by
    rw [← integral_const_mul, ← integral_sub hi jG]
    have j24 : IntegrableOn (fun u => (2 * (q * R) + |κ|) * (u ^ 2 * G u) + |κ| * (B * N / 6) * (u ^ 4 * G u)) (Set.Ioc 0 (1 / q)) := j2.add j4
    refine abs_integral_le_integral_abs.trans ((setIntegral_mono_on (hi.sub jG).abs j24 measurableSet_Ioc hpt).trans ?_)
    rw [integral_add j2 j4, integral_const_mul, integral_const_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (mono _ i2 fun u => by simp only [hG]; positivity) (by positivity))
      (mul_le_mul_of_nonneg_left (mono _ i4 fun u => by simp only [hG]; positivity) (by positivity))
  have E2 := setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi (hGi.mono_set hsa) (hGi.mono_set (Set.Ioi_subset_Ioi ha0.le))
  rw [Set.Ioc_union_Ioi_eq_Ioi ha0.le] at E2
  have E3 : ∫ u in Set.Ioi (1 / q), G u ≤ q ^ 6 * ∫ u in Set.Ioi 0, u ^ 6 * G u := gauss_six_tail hN hq0
  have m6 : √N * ∫ u in Set.Ioi 0, u ^ 6 * G u = 15 * √(π / 2) / N ^ 3 := gm6 hN
  set I6 := ∫ u in Set.Ioi (0 : ℝ), u ^ 6 * G u
  have E4 : 0 ≤ ∫ u in Set.Ioi (1 / q), G u := integral_nonneg fun u => (exp_pos _).le
  have m0 : √N * ∫ u in Set.Ioi 0, G u = √(π / 2) := gm0 hN
  have m2 : √N * ∫ u in Set.Ioi 0, u ^ 2 * G u = √(π / 2) / N := gm2 hN
  have m4 : √N * ∫ u in Set.Ioi 0, u ^ 4 * G u = 3 * √(π / 2) / N ^ 2 := gm4 hN
  set X := ∫ u in Set.Ioc 0 (1 / q), sQ k v u * gS p u
  set Y := ∫ u in Set.Ioc 0 (1 / q), G u
  set Z := ∫ u in Set.Ioi (1 / q), G u
  set I2 := ∫ u in Set.Ioi 0, u ^ 2 * G u
  set I4 := ∫ u in Set.Ioi 0, u ^ 4 * G u
  have e2 : √N * X - √(π / 2) * κ = √N * ((X - κ * Y) - κ * Z) := by rw [← m0, E2]; ring
  rw [e2, abs_mul, abs_of_pos hs]
  calc _ ≤ √N * (((2 * (q * R) + |κ|) * I2 + |κ| * (B * N / 6) * I4) + |κ| * (q ^ 6 * I6)) := by
        gcongr
        refine (abs_sub _ _).trans (add_le_add E1 ?_)
        rw [abs_mul, abs_of_nonneg E4]; gcongr
    _ = (2 * (q * R) + |κ|) * (√N * I2) + |κ| * (B * N / 6) * (√N * I4) + |κ| * q ^ 6 * (√N * I6) := by ring
    _ = _ := by rw [m2, m4, m6]; field_simp; ring

lemma sign_cost (hq : Peak k q) (h : Profile k p d) (v : Fin n → ℝ) (hv : dot v v = 1) :
    2 * (q * √(theta k * N k) / N k) + |dot v (kr k)| * ((1 + theta k / 2) / N k) +
        |dot v (kr k)| * (15 * q ^ 6 / N k ^ 3) ≤
      2 * d * √(theta k) + 1 / 10 ^ 8 + (if |dot v (kr k)| ≤ 4 then 0 else 8 * z k) := by
  have hp := h.pos
  have hs := sqrt_pos.mpr hp
  have hb := profile_theta h
  have hn : dot (kr k) (kr k) = N k := dot_self_eq _
  have h1 : q * √(theta k * N k) / N k ≤ d * √(theta k) := by
    rw [sqrt_mul hb.le]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (hq.scaled h) (sqrt_nonneg _))
    rw [z]
    field_simp
    rw [sq_sqrt hp.le]
  have h2 : 15 * q ^ 6 / N k ^ 3 ≤ 1 / N k := by
    have h4 := hq.four.trans (profile_four h)
    have hq' := (div_le_iff₀ hp).mp (hq.ratio h)
    have h5 := mul_le_mul h4 hq' (sq_nonneg _) (by positivity)
    field_simp
    nlinarith [sq_nonneg (N k)]
  have h3 : (1 + theta k / 2) / N k ≤ 6 / N k := by gcongr; linarith [h.fourth]
  have h4 := mul_le_mul_of_nonneg_left (add_le_add h3 h2) (abs_nonneg (dot v (kr k)))
  have h5 : |dot v (kr k)| * (6 / N k + 1 / N k) ≤ 1 / 10 ^ 8 +
      (if |dot v (kr k)| ≤ 4 then 0 else 8 * z k) := by
    rw [← add_div, show (6 : ℝ) + 1 = 7 by norm_num]
    split_ifs with ht
    · refine (mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ 7 / N k)).trans ?_
      rw [show (7 : ℝ) / N k = 7 * (1 / N k) by ring]
      linarith [profile_inv h]
    · have hh := abs_dot_le v (kr k)
      rw [hv, sqrt_one, one_mul, hn] at hh
      refine (mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ 7 / N k)).trans ?_
      have he : √(N k) * (7 / N k) = 7 * z k := by
        rw [z]; field_simp; rw [sq_sqrt hp.le]
      rw [he]
      have : 0 ≤ z k := by unfold z; positivity
      linarith
  linarith

theorem corr (h : Profile k p d) (v : Fin n → ℝ) (hv : dot v v = 1) :
    |Ex (fun x => Real.sign (lin (kr k) x) * lin v x) / P k - dot (kr k) v| ≤
      2 * d * √(theta k) + 1 / 10 ^ 7 + (if |dot (kr k) v| ≤ 4 then 0 else 8 * z k) := by
  obtain ⟨q, hq⟩ := peak_exists h
  have hN := h.pos
  have hB := profile_theta h
  have h4 : ∑ i, kr k i ^ 4 ≤ theta k * N k := by rw [theta, div_mul_cancel₀ _ hN.ne']
  have hq0 := hq.pos
  have hs := sqrt_pos.mpr hN
  have ha0 : 0 < 1 / q := by positivity
  have ha2 := hq.end_le
  have hf := Ex_sign_fold k _ h.par (lin v)
  change IntegrableOn (fun u => sQ (kr k) v u * gS (p : ℕ) u) (Set.Ioc 0 (π / 2)) ∧
    Ex (fun x => Real.sign (lin (kr k) x) * lin v x) = 2 / π * ∫ u in Set.Ioc 0 (π / 2), sQ (kr k) v u * gS (p : ℕ) u at hf
  obtain ⟨f1, f2⟩ := hf
  have i1 := f1.mono_set (Set.Ioc_subset_Ioc_right ha2)
  have i2 := f1.mono_set (Set.Ioc_subset_Ioc_left (b := π / 2) ha0.le)
  have e := setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc i1 i2
  rw [Set.Ioc_union_Ioc_eq_Ioc ha0.le ha2] at e
  have h1 := sign_near (kr k) v (p : ℕ) hv.le hN hB rfl h4 hq0 hq.one hq.bound i1
  have h2 := sign_far hq h v hv.le (p : ℕ) i2
  have h3 := h1.trans (mul_le_mul_of_nonneg_left (sign_cost hq h v hv) (sqrt_nonneg _))
  set X := ∫ u in Set.Ioc 0 (1 / q), sQ (kr k) v u * gS (p : ℕ) u
  set Y := ∫ u in Set.Ioc (1 / q) (π / 2), sQ (kr k) v u * gS (p : ℕ) u
  have hk : k0 = 2 / π * √(π / 2) := by rw [← gm0 hN, gauss_half hN]; ring
  rw [dot_comm (kr k) v, f2, e, P, z, hk]
  have hroot : 0 < √(π / 2) := by positivity
  rw [show 2 / π * (X + Y) / (2 / π * √(π / 2) * (1 / √(N k))) - dot v (kr k) =
      ((√(N k) * X - √(π / 2) * dot v (kr k)) + √(N k) * Y) / √(π / 2) by field_simp; ring,
    abs_div, abs_of_pos hroot, div_le_iff₀ hroot]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul (√(N k)), abs_of_pos hs]
  unfold z at h3
  linarith only [h2, h3, root_lo]

end Halfspace.X
