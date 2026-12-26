import Half.Conc

/-! # The sign of the integer form against linear forms -/

namespace Halfspace

open Real Filter Topology MeasureTheory Finset

/-- The mean of `sin (k.x u) v.x`. -/
noncomputable def sQ {n : ℕ} (k v : Fin n → ℝ) (u : ℝ) : ℝ := Ex fun x => sin (lin k x * u) * lin v x

lemma sQ_one {n : ℕ} (k : Fin n → ℝ) (u : ℝ) (i : Fin n) :
    Ex (fun x => sin (lin k x * u) * sg (x i)) = sin (u * k i) * ∏ l ∈ univ.erase i, cos (u * k l) := by
  classical
  have h1 : ∀ x : Cube n, sin (lin k x * u) * sg (x i) = -cos (lin (fun l => u * k l + if l = i then π / 2 else 0) x + 0) := fun x => by
    have e : lin (fun l => u * k l + if l = i then π / 2 else 0) x = lin k x * u + π / 2 * sg (x i) := by
      simp only [lin, add_mul, sum_add_distrib, sum_mul, ite_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]
      congr 1; exact sum_congr rfl fun l _ => by ring
    have hsg : sg (x i) = 1 ∨ sg (x i) = -1 := by unfold sg; split_ifs <;> simp
    rw [e, add_zero]
    rcases hsg with h | h <;> rw [h]
    · rw [show lin k x * u + π / 2 * 1 = lin k x * u + π / 2 by ring, cos_add_pi_div_two]; ring
    · rw [show lin k x * u + π / 2 * -1 = lin k x * u - π / 2 by ring, cos_sub_pi_div_two]; ring
  have h2 : ∏ l, cos (u * k l + if l = i then π / 2 else 0) = -sin (u * k i) * ∏ l ∈ univ.erase i, cos (u * k l) := by
    have a1 := Finset.mul_prod_erase univ (fun l => cos (u * k l + if l = i then π / 2 else 0)) (mem_univ i)
    have a2 : ∏ l ∈ univ.erase i, cos (u * k l + if l = i then π / 2 else 0) = ∏ l ∈ univ.erase i, cos (u * k l) :=
      Finset.prod_congr rfl fun l hl => by simp only [ne_of_mem_erase hl, ite_false, add_zero]
    have a3 : cos (u * k i + if i = i then π / 2 else 0) = -sin (u * k i) := by simp only [ite_true]; exact cos_add_pi_div_two _
    rw [← a1, a2, a3]
  rw [Ex_congr h1, Ex_neg, Ex_cos (fun l => u * k l + if l = i then π / 2 else 0) 0, cos_zero, one_mul, h2]; ring

lemma sQ_eq {n : ℕ} (k v : Fin n → ℝ) (u : ℝ) : sQ k v u = ∑ i, v i * (sin (u * k i) * ∏ l ∈ univ.erase i, cos (u * k l)) := by
  have : ∀ x, sin (lin k x * u) * lin v x = ∑ i, v i * (sin (lin k x * u) * sg (x i)) := fun x => by
    rw [show lin v x = ∑ i, v i * sg (x i) from rfl, mul_sum]; exact sum_congr rfl fun i _ => by ring
  rw [sQ, Ex_congr this, Ex_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Ex_mul_left, sQ_one]

lemma abs_sin_le_dpi (y : ℝ) : |sin y| ≤ dpi y := by
  have h1 : cos y ^ 2 = cos (dpi y) ^ 2 := by rw [← abs_cos_dpi, sq_abs]
  have h2 := sin_sq_add_cos_sq y
  have h3 := sin_sq_add_cos_sq (dpi y)
  have h4 : sin (dpi y) ^ 2 ≤ dpi y ^ 2 := sin_sq_le_sq
  refine abs_le_of_sq_le_sq ?_ (dpi_nonneg y)
  linarith

lemma sQ_le {n : ℕ} (k v : Fin n → ℝ) (hv : dot v v ≤ 1) (u : ℝ) : |sQ k v u| ≤ exp (π ^ 2 / 8) * exp (-(1 / 4) * D k u ^ 2) := by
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
  have h3 : D k u ≤ exp (1 / 4 * D k u ^ 2) := by
    have := add_one_le_exp (1 / 4 * D k u ^ 2); nlinarith [sq_nonneg (D k u - 2)]
  rw [sQ_eq]
  calc _ ≤ ∑ i, exp (π ^ 2 / 8) * exp (-(1 / 2) * D k u ^ 2) * (|v i| * dpi (u * k i)) :=
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => h1 i)
    _ = exp (π ^ 2 / 8) * exp (-(1 / 2) * D k u ^ 2) * ∑ i, |v i| * dpi (u * k i) := by rw [mul_sum]
    _ ≤ exp (π ^ 2 / 8) * exp (-(1 / 2) * D k u ^ 2) * exp (1 / 4 * D k u ^ 2) := by gcongr; exact h2.trans h3
    _ = _ := by rw [mul_assoc, ← exp_add]; ring_nf

lemma tan_sub_le {y : ℝ} (h : |y| ≤ 1) : |sin y / cos y - y| ≤ |y| ^ 3 := by
  have hc : 1 / 2 ≤ cos y := by
    have := one_sub_sq_div_two_le_cos (x := y)
    have : y ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) h
    linarith
  have h1 := abs_sin_sub_le y
  have h2 := one_sub_cos_le y
  have e : sin y / cos y - y = ((sin y - y) + y * (1 - cos y)) / cos y := by field_simp; ring
  have h3 : |(sin y - y) + y * (1 - cos y)| ≤ |y| ^ 3 / 6 + |y| * (|y| ^ 2 / 2) - 0 := by
    rw [sub_zero]
    refine (abs_add_le _ _).trans (add_le_add h1 ?_)
    rw [abs_mul, sq_abs]; gcongr
  have h5 : |(sin y - y) + y * (1 - cos y)| ≤ |y| ^ 3 / 2 := by
    -- `sin y - y` and `y (1 - cos y)` have different signs
    have key : ∀ y : ℝ, 0 ≤ y → |(sin y - y) + y * (1 - cos y)| ≤ y ^ 3 / 2 := fun y hy => by
      have a1 := sin_le hy
      have a2 := one_sub_sq_div_two_le_cos (x := y)
      have a3 : y - y ^ 3 / 6 ≤ sin y := by
        rcases hy.eq_or_lt with h | h
        · simp [← h]
        · exact (sin_gt_sub_cube h).le
      have a4 := mul_nonneg hy (one_sub_cos_nonneg y)
      have a5 := mul_le_mul_of_nonneg_left a2 hy
      have a6 : 0 ≤ y ^ 3 := by positivity
      rw [abs_le]; constructor <;> nlinarith
    rcases abs_choice y with h' | h'
    · rw [h']; exact key y (by rw [← h']; exact abs_nonneg y)
    · have := key (-y) (by rw [← h']; exact abs_nonneg y)
      rw [sin_neg, cos_neg, show -sin y - -y + -y * (1 - cos y) = -((sin y - y) + y * (1 - cos y)) by ring, abs_neg] at this
      rw [h']; exact this
  rw [e, abs_div, abs_of_pos (by linarith : 0 < cos y), div_le_iff₀ (by linarith)]
  have : 0 ≤ |y| ^ 3 := by positivity
  nlinarith

/-- Near zero: `Q = ψ (u v.k + error)`. -/
lemma sQ_near {n : ℕ} (k v : Fin n → ℝ) (hv : dot v v ≤ 1) {u q S : ℝ} (hu0 : 0 < u) (hu : ∀ i, |u * k i| ≤ 1) (hq : ∀ i, |k i| ≤ q)
    (hq0 : 0 ≤ q) (h4 : ∑ i, k i ^ 4 ≤ S ^ 2) (hS : 0 ≤ S) : ∃ e, sQ k v u = psi k u * (u * dot v k + e) ∧ |e| ≤ u ^ 3 * (q * S) := by
  refine ⟨∑ i, v i * (sin (u * k i) / cos (u * k i) - u * k i), ?_, ?_⟩
  · have hT : u * dot v k + ∑ i, v i * (sin (u * k i) / cos (u * k i) - u * k i) = ∑ i, v i * (sin (u * k i) / cos (u * k i)) := by
      rw [dot, mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun i _ => by ring
    rw [sQ_eq, hT, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    have hc : cos (u * k i) ≠ 0 := by
      have := one_sub_sq_div_two_le_cos (x := u * k i)
      have : (u * k i) ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (hu i)
      intro h; linarith
    rw [psi, ← mul_prod_erase univ _ (mem_univ i)]
    field_simp
  · have h1 : ∑ i, |v i| * |k i| ^ 3 ≤ q * S := by
      refine le_of_sq_le_sq ?_ (by positivity)
      calc _ ≤ (∑ i, |v i| ^ 2) * ∑ i, (|k i| ^ 3) ^ 2 := sum_mul_sq_le_sq_mul_sq _ _ _
        _ ≤ 1 * ∑ i, q ^ 2 * k i ^ 4 := by
            gcongr with i
            · simp only [sq_abs]; rw [← dot_self_eq]; exact hv
            · calc (|k i| ^ 3) ^ 2 = |k i| ^ 2 * |k i| ^ 4 := by ring
                _ ≤ q ^ 2 * |k i| ^ 4 := by gcongr; exact hq i
                _ = _ := by rw [Even.pow_abs (by decide)]
        _ ≤ 1 * (q ^ 2 * S ^ 2) := by rw [← mul_sum]; gcongr
        _ = _ := by ring
    calc _ ≤ ∑ i, |v i * (sin (u * k i) / cos (u * k i) - u * k i)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, u ^ 3 * (|v i| * |k i| ^ 3) := by
          refine sum_le_sum fun i _ => ?_
          rw [abs_mul]
          calc _ ≤ |v i| * |u * k i| ^ 3 := by gcongr; exact tan_sub_le (hu i)
            _ = _ := by rw [abs_mul, abs_of_pos hu0]; ring
      _ ≤ _ := by rw [← mul_sum]; gcongr

lemma gS_bounds (p : ℤ) {u : ℝ} (hu : u ∈ Set.Ioc 0 (π / 2)) : |gS p u| ≤ 2 / u ∧ |u * gS p u - 1| ≤ u ^ 2 := by
  have h0 := hu.1
  have hs := sin_pos' hu
  have hc := cos_nonneg' hu
  have hc1 := cos_le_one u
  have h1 : u / 2 ≤ sin u := by
    have := mul_le_sin h0.le hu.2
    have : 1 / 2 ≤ 2 / π := by rw [div_le_div_iff₀ (by norm_num) pi_pos]; linarith [pi_lt_four]
    nlinarith
  have h2 := sin_le h0.le
  have h3 := (sin_gt_sub_cube h0).le
  have h4 := one_sub_sq_div_two_le_cos (x := u)
  have h5 := tan_quartic h0.le hu.2
  have h6 : 0 ≤ cos u * u ^ 3 := by positivity
  have h7 : 0 < u ^ 3 := by positivity
  unfold gS
  split_ifs
  · constructor
    · rw [abs_of_nonneg (by positivity), div_le_div_iff₀ hs h0]; nlinarith
    · rw [show u * (cos u / sin u) - 1 = (u * cos u - sin u) / sin u by field_simp, abs_div, abs_of_pos hs, div_le_iff₀ hs, abs_le]
      constructor <;> nlinarith [mul_nonneg (sq_nonneg u) hs.le, mul_le_mul_of_nonneg_left h4 h0.le, mul_le_mul_of_nonneg_left h1 (sq_nonneg u)]
  · constructor
    · rw [abs_of_nonneg (by positivity), div_le_div_iff₀ hs h0]; nlinarith
    · rw [show u * (1 / sin u) - 1 = (u - sin u) / sin u by field_simp, abs_div, abs_of_pos hs, div_le_iff₀ hs, abs_le]
      constructor <;> nlinarith [mul_nonneg (sq_nonneg u) hs.le, mul_le_mul_of_nonneg_left h1 (sq_nonneg u)]

/-- One vector: the integral up to `1 / q`. -/
lemma sQ_part {n : ℕ} (k v : Fin n → ℝ) (p : ℤ) (hv : dot v v ≤ 1) {N B q : ℝ} (hN : 0 < N) (hB : 0 < B) (h2 : ∑ i, k i ^ 2 = N)
    (h4 : ∑ i, k i ^ 4 ≤ B * N) (hq0 : 0 < q) (hq1 : 1 ≤ q) (hk : ∀ i, |k i| ≤ q) (hi : IntegrableOn (fun u => sQ k v u * gS p u) (Set.Ioc 0 (1 / q))) :
    |√N * (∫ u in Set.Ioc 0 (1 / q), sQ k v u * gS p u) - √(π / 2) * dot v k|
      ≤ √(π / 2) * (2 * (q * √(B * N) / N) + |dot v k| * ((1 + B / 2) / N) + |dot v k| * (q ^ 2 / N)) := by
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
  have E3 : ∫ u in Set.Ioi (1 / q), G u ≤ q ^ 2 * ∫ u in Set.Ioi 0, u ^ 2 * G u := by
    have := gm_tail hN ha0 0
    simpa only [pow_zero, one_mul, zero_add, show 1 / (1 / q) ^ 2 = q ^ 2 by field_simp] using this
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
  calc _ ≤ √N * (((2 * (q * R) + |κ|) * I2 + |κ| * (B * N / 6) * I4) + |κ| * (q ^ 2 * I2)) := by
        gcongr
        refine (abs_sub _ _).trans (add_le_add E1 ?_)
        rw [abs_mul, abs_of_nonneg E4]; gcongr
    _ = (2 * (q * R) + |κ|) * (√N * I2) + |κ| * (B * N / 6) * (√N * I4) + |κ| * q ^ 2 * (√N * I2) := by ring
    _ = _ := by rw [m2, m4]; field_simp; ring

/-- One vector: the integral from `1 / q`. -/
lemma sQ_far {n : ℕ} (k v : Fin n → ℝ) (p : ℤ) (hv : dot v v ≤ 1) {a : ℝ} (ha : 0 < a) (hi : IntegrableOn (fun u => sQ k v u * gS p u) (Set.Ioc a (π / 2))) :
    |∫ u in Set.Ioc a (π / 2), sQ k v u * gS p u| ≤ 4 * exp (π ^ 2 / 8) * ∫ u in Set.Ioc a (π / 2), exp (-(1 / 4) * D k u ^ 2) / u ^ 2 := by
  have h : ContinuousOn (fun u => exp (-(1 / 4) * D k u ^ 2) / u ^ 2) (Set.Icc a (π / 2)) :=
    (exp_D_cont k (1 / 4)).continuousOn.div (continuous_pow 2).continuousOn fun u hu => pow_ne_zero 2 (ha.trans_le hu.1).ne'
  have h' := ((h.integrableOn_Icc (μ := volume)).mono_set Set.Ioc_subset_Icc_self).const_mul (4 * exp (π ^ 2 / 8))
  rw [← integral_const_mul]
  refine abs_integral_le_integral_abs.trans (setIntegral_mono_on hi.abs h' measurableSet_Ioc fun u hu => ?_)
  have hu0 := ha.trans hu.1
  have b1 := (gS_bounds p ⟨hu0, hu.2⟩).1
  have b2 : 2 / u ≤ 4 / u ^ 2 := by
    rw [div_le_div_iff₀ hu0 (by positivity)]
    nlinarith [hu.2, pi_lt_four]
  rw [abs_mul]
  calc _ ≤ exp (π ^ 2 / 8) * exp (-(1 / 4) * D k u ^ 2) * (4 / u ^ 2) := by
        gcongr
        · exact sQ_le k v hv u
        · exact b1.trans b2
    _ = _ := by ring

theorem Lat.sign_lin {n : ℕ → ℕ} (L : Lat n) (v : ∀ m, Fin (n m) → ℝ) (hv : ∀ m, dot (v m) (v m) ≤ 1)
    (ho : Tendsto (fun m => dot (v m) (L.kr m) / √(L.N m)) atTop (𝓝 0)) : ∀ ε > 0, ∀ᶠ m in atTop,
    |√(L.N m) * Ex (fun x => Real.sign (lin (L.kr m) x) * lin (v m) x) - k0 * dot (v m) (L.kr m)| ≤ ε := by
  intro ε hε
  have hB := L.B_pos
  have hc0 : 0 < √(π / 2) := sqrt_pos.2 (by positivity)
  set K := √(π / 2) * (2 * √L.B + (1 + L.B / 2) + √L.B) with hK
  have hKp : 0 < K := by positivity
  set δ := ε / (2 * K) with hδ
  have hδp : 0 < δ := by positivity
  filter_upwards [L.far (c := 1 / 4) (by norm_num) (ε / (8 * exp (π ^ 2 / 8))) (by positivity), L.N_pos, L.four', L.max_entry,
    L.entry_small δ hδp, (Metric.tendsto_nhds.1 ho) δ hδp, L.sqrtN_top.eventually_ge_atTop 1]
    with m h1 hN h4 ⟨q, hq0, hq1, hq2, hq3, hq4⟩ h5 h6 h7
  have hs := sqrt_pos.2 hN
  have hss := mul_self_sqrt hN.le
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hs, div_lt_iff₀ hs] at h6
  have ha0 : 0 < 1 / q := by positivity
  have ha2 : 1 / q ≤ π / 2 := by
    have : 1 / q ≤ 1 := by rw [div_le_one hq0]; exact hq3
    linarith [pi_gt_three]
  have hf := Ex_sign_fold (L.k m) _ (L.par m) (lin (v m))
  change IntegrableOn (fun u => sQ (L.kr m) (v m) u * gS (L.p : ℕ) u) (Set.Ioc 0 (π / 2)) ∧
    Ex (fun x => Real.sign (lin (L.kr m) x) * lin (v m) x) = 2 / π * ∫ u in Set.Ioc 0 (π / 2), sQ (L.kr m) (v m) u * gS (L.p : ℕ) u at hf
  obtain ⟨f1, f2⟩ := hf
  have i1 := f1.mono_set (Set.Ioc_subset_Ioc_right ha2)
  have i2 := f1.mono_set (Set.Ioc_subset_Ioc_left (b := π / 2) ha0.le)
  have e := setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc i1 i2
  rw [Set.Ioc_union_Ioc_eq_Ioc ha0.le ha2] at e
  have P1 := sQ_part (L.kr m) (v m) (L.p : ℕ) (hv m) hN hB rfl h4 hq0 hq3 hq1 i1
  have P2 := mul_le_mul_of_nonneg_left (sQ_far (L.kr m) (v m) (L.p : ℕ) (hv m) ha0 i2) hs.le
  have h7' := h1 q hq0 hq1 hq2
  rw [integral_Icc_eq_integral_Ioc] at h7'
  set κ := dot (v m) (L.kr m)
  set X := ∫ u in Set.Ioc 0 (1 / q), sQ (L.kr m) (v m) u * gS (L.p : ℕ) u
  set Y := ∫ u in Set.Ioc (1 / q) (π / 2), sQ (L.kr m) (v m) u * gS (L.p : ℕ) u
  set F := ∫ u in Set.Ioc (1 / q) (π / 2), exp (-(1 / 4) * D (L.kr m) u ^ 2) / u ^ 2
  have P3 : √(L.N m) * |Y| ≤ ε / 2 := by
    calc _ ≤ 4 * exp (π ^ 2 / 8) * (√(L.N m) * F) := by linarith
      _ ≤ 4 * exp (π ^ 2 / 8) * (ε / (8 * exp (π ^ 2 / 8))) := by gcongr
      _ = _ := by field_simp; norm_num
  have hsB : √(L.B * L.N m) = √L.B * √(L.N m) := sqrt_mul hB.le _
  have hqs : q ≤ δ * √(L.N m) := by obtain ⟨i, hi⟩ := hq2; rw [← hi]; exact h5 i
  have P4 : √(π / 2) * (2 * (q * √(L.B * L.N m) / L.N m) + |κ| * ((1 + L.B / 2) / L.N m) + |κ| * (q ^ 2 / L.N m)) ≤ ε / 2 := by
    have a1 : q * √(L.B * L.N m) / L.N m ≤ δ * √L.B := by
      rw [div_le_iff₀ hN, hsB]
      calc _ ≤ δ * √(L.N m) * (√L.B * √(L.N m)) := by gcongr
        _ = δ * √L.B * (√(L.N m) * √(L.N m)) := by ring
        _ = _ := by rw [hss]
    have a2 : |κ| * ((1 + L.B / 2) / L.N m) ≤ δ * (1 + L.B / 2) := by
      calc _ ≤ δ * √(L.N m) * ((1 + L.B / 2) / (√(L.N m) * √(L.N m))) := by rw [hss]; gcongr
        _ = δ * (1 + L.B / 2) * (1 / √(L.N m)) := by field_simp
        _ ≤ δ * (1 + L.B / 2) * 1 := by gcongr; rw [div_le_one hs]; exact h7
        _ = _ := mul_one _
    have a3 : |κ| * (q ^ 2 / L.N m) ≤ δ * √L.B := by
      calc _ ≤ δ * √(L.N m) * (√L.B * √(L.N m) / (√(L.N m) * √(L.N m))) := by rw [hss, ← hsB]; gcongr
        _ = _ := by field_simp
    calc _ ≤ √(π / 2) * (2 * (δ * √L.B) + δ * (1 + L.B / 2) + δ * √L.B) := by gcongr
      _ = K * δ := by rw [hK]; ring
      _ = _ := by rw [hδ]; field_simp
  have hk : k0 = 2 / π * √(π / 2) := by rw [← gm0 hN, gauss_half hN]; ring
  have e3 : √(L.N m) * Ex (fun x => Real.sign (lin (L.kr m) x) * lin (v m) x) - k0 * κ
      = 2 / π * ((√(L.N m) * X - √(π / 2) * κ) + √(L.N m) * Y) := by rw [f2, e, hk]; ring
  rw [e3, abs_mul, abs_of_pos (by positivity : 0 < 2 / π)]
  have h2pi : 2 / π ≤ 1 := by rw [div_le_one pi_pos]; linarith [pi_gt_three]
  calc _ ≤ 1 * (ε / 2 + ε / 2) := by
        gcongr
        refine (abs_add_le _ _).trans (add_le_add (P1.trans P4) ?_)
        rw [abs_mul, abs_of_pos hs]; exact P3
    _ = _ := by ring

end Halfspace
