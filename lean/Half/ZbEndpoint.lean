import Half.ZInterface

/-! # The second peak of a doubled profile -/

namespace Halfspace.Z
open Real Finset MeasureTheory Filter X
variable {n : ℕ} {k : Fin n → ℤ} {d w : ℝ}

/-- The distance before reaching a half-period. -/
lemma half_dpi (j : ℤ) {y : ℝ} (hy : 0 ≤ y) (hy' : y ≤ π / 4) :
    y ≤ dpi (π / 2 * j - y) := by
  let t := π / 2 * j - y
  have h1 := dpi_add_le t t
  have h2 := dpi_add_le (t + t) (-(π * j))
  have h3 := dpi_le_int (π * j) j
  rw [sub_self, abs_zero] at h3
  rw [dpi_neg, show t + t + -(π * j) = -(2 * y) by unfold t; ring, dpi_neg,
    dpi_eq (by rw [abs_of_nonneg (by positivity : 0 ≤ 2 * y)]; linarith),
    abs_of_nonneg (by positivity : 0 ≤ 2 * y)] at h2
  change y ≤ dpi t
  linarith

lemma odd_cos (j : ℤ) (hj : j % 2 = 1) (b : ℝ) :
    |cos (π / 2 * j + b)| ≤ |b| := by
  have hc : cos (π / 2 * j) = 0 := by
    have e := cos_two_mul (π / 2 * j)
    rw [show 2 * (π / 2 * j) = j * π by ring, cos_int_mul_pi', hj] at e
    norm_num at e
    nlinarith
  rw [cos_add, hc, zero_mul, zero_sub, abs_neg, abs_mul]
  exact (mul_le_mul (abs_sin_le_one _) abs_sin_le_abs (abs_nonneg _) zero_le_one).trans
    (by rw [one_mul])

lemma Double.entry (h : Double k d) (i : Fin n) :
    kr k i ≤ 0.026 * √(N k) := by
  have hb := (h.bound i).trans h.d_le
  rwa [z, one_div, inv_mul_eq_div, div_le_iff₀ (sqrt_pos.mpr h.pos)] at hb

lemma Double.dpi_near (h : Double k d) (hw : 0 ≤ w) (hl : w * √(N k) ≤ 20) (i : Fin n) :
    w * kr k i ≤ dpi ((π / 2 - w) * kr k i) := by
  rw [sub_mul]
  exact half_dpi (k i) (mul_nonneg hw (kr_nonneg h.nn i))
    (by linarith [mul_le_mul_of_nonneg_left (h.entry i) hw, pi_gt_three])

lemma Double.d_near (h : Double k d) (hw : 0 ≤ w) (hl : w * √(N k) ≤ 20) :
    w ^ 2 * N k ≤ D (kr k) (π / 2 - w) ^ 2 := by
  rw [D_sq, N, mul_sum]
  exact sum_le_sum fun i _ => by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg hw (kr_nonneg h.nn i)) (h.dpi_near hw hl i) _

lemma two_dpi (hw : 0 ≤ w) (hu : w ≤ π / 4) :
    2 * w ≤ dpi ((π / 2 - w) * 2) := by
  have h := dpi_add_le ((π / 2 - w) * 2) (-π)
  have h0 := dpi_le_int π 1
  norm_num at h0
  rw [show (π / 2 - w) * 2 + -π = -(2 * w) by ring, dpi_neg, dpi_neg,
    dpi_eq (by rw [abs_of_nonneg (by positivity : 0 ≤ 2 * w)]; linarith),
    abs_of_nonneg (by positivity : 0 ≤ 2 * w)] at h
  linarith

lemma Double.two_sum (h : Double k d) (w : ℝ) :
    0.14 * (w ^ 2 * N k) ≤ ∑ _i ∈ twos k, (2 * w) ^ 2 := by
  rw [sum_const, nsmul_eq_mul]
  linarith [mul_le_mul_of_nonneg_right h.many (sq_nonneg w)]

lemma Double.d_far (h : Double k d) (hw : 0 ≤ w) (hu : w ≤ π / 4) :
    0.14 * (w ^ 2 * N k) ≤ D (kr k) (π / 2 - w) ^ 2 := by
  rw [D_sq]
  refine (h.two_sum w).trans (le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (subset_univ (twos k)) (fun _ _ _ => sq_nonneg _)))
  refine sum_le_sum fun i hi => ?_
  rw [show kr k i = 2 by simp [kr, (mem_filter.mp hi).2]]
  exact pow_le_pow_left₀ (by positivity) (two_dpi hw hu) 2

/-- Shifting an arbitrary factor costs two times the squared shift in the exponent. -/
lemma cos_cost {a y : ℝ} (hy : 0 ≤ y) (ha : y ≤ dpi a) (b : ℝ) :
    |cos (a + b)| ≤ exp (2 * b ^ 2 - 0.4 * y ^ 2) := by
  refine (abs_cos_le _).trans (exp_le_exp.mpr ?_)
  have h1 := dpi_add_le (a + b) (-b)
  rw [add_neg_cancel_right, dpi_neg] at h1
  have h2 : y ≤ dpi (a + b) + |b| := by linarith [dpi_le_abs b]
  nlinarith [pow_le_pow_left₀ hy h2 2, sq_nonneg (dpi (a + b) - 4 * |b|), sq_abs b]

/-- For a selected odd factor we pay the same shift cost, with an additional
factor of one half and a saving of one half in the exponent. -/
lemma odd_cost {a b y t : ℝ} (hy : 0 ≤ y) (ht : y ≤ t) (ha : |cos a| ≤ |b| + y) :
    |cos a| ≤ (1 / 2) * exp (2 * b ^ 2 - 0.4 * y ^ 2 + (2 * t - 1 / 2 + 0.4 * t ^ 2)) := by
  have he := add_one_le_exp (2 * b ^ 2 - 0.4 * y ^ 2 + (2 * t - 1 / 2 + 0.4 * t ^ 2))
  nlinarith [sq_nonneg (|b| - 1 / 2), sq_abs b, pow_le_pow_left₀ hy ht 2]

lemma Double.odd_bound (h : Double k d) (hw : 0 ≤ w) {i : Fin n} (hi : i ∈ odds k) (b : ℝ) :
    |cos ((π / 2 - w) * kr k i + b)| ≤ |b| + w * kr k i := by
  rw [show (π / 2 - w) * kr k i + b = π / 2 * kr k i + (b - w * kr k i) by ring]
  refine (odd_cos (k i) (mem_filter.mp hi).2 _).trans ((abs_sub _ _).trans ?_)
  rw [abs_of_nonneg (mul_nonneg hw (kr_nonneg h.nn i))]

lemma exp_quarter : exp 0.24 ≤ 1.28 := by
  have h : exp 0.03 ≤ (0.97 : ℝ)⁻¹ := by
    rw [← neg_neg (0.03 : ℝ), exp_neg]
    exact inv_anti₀ (by norm_num) (by linarith [add_one_le_exp (-0.03)])
  have hh := pow_le_pow_left₀ (exp_pos _).le h 8
  rw [← exp_natCast_mul, show (↑(8 : ℕ) : ℝ) * 0.03 = 0.24 by norm_num] at hh
  exact hh.trans (by norm_num)

lemma shift_exponent (x : ℝ) :
    2 - 0.4 * x ^ 2 + 4 * (2 * (0.026 * x) - 1 / 2 + 0.4 * (0.026 * x) ^ 2) ≤
      0.24 - 0.35 * x ^ 2 := by
  nlinarith [sq_nonneg (x - 13 / 6), sq_nonneg x]

lemma Double.shift_near (h : Double k d) (v : Fin n → ℝ) (hv : dot v v = 1)
    (hw : 0 ≤ w) (hl : w * √(N k) ≤ 20) :
    |slF (kr k) v 0 0 (π / 2 - w)| ≤ 0.08 * exp (-(0.7 * N k / 2) * w ^ 2) := by
  obtain ⟨J, hj, hc⟩ := exists_subset_card_eq h.odd
  let x := w * √(N k)
  let t := 0.026 * x
  let c := 2 * t - 1 / 2 + 0.4 * t ^ 2
  have hpt (i : Fin n) : |cos ((π / 2 - w) * kr k i + v i)| ≤
      (if i ∈ J then (1:ℝ)/2 else 1) *
      exp (2 * v i ^ 2 - 0.4 * (w * kr k i) ^ 2 + (if i ∈ J then c else 0)) := by
    have hy := mul_nonneg hw (kr_nonneg h.nn i)
    by_cases hi : i ∈ J
    · rw [ite_eq_left hi, ite_eq_left hi]
      exact odd_cost hy (show w * kr k i ≤ t by
        unfold t x; linarith [mul_le_mul_of_nonneg_left (h.entry i) hw])
        (h.odd_bound hw (hj hi) _)
    · rw [ite_eq_right hi, ite_eq_right hi, one_mul, add_zero]
      exact cos_cost hy (h.dpi_near hw hl i) _
  rw [slF_eq, zero_mul, sub_zero, cos_zero, one_mul, abs_prod]
  refine (prod_le_prod₀ (fun i _ => abs_nonneg _) (fun i _ => hpt i)).trans ?_
  rw [prod_mul_distrib, prod_ite_mem, univ_inter, prod_const, hc, ← exp_sum,
    sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, ← dot_self_eq, hv,
    sum_ite_mem, univ_inter, sum_const, hc, nsmul_eq_mul]
  have hs : ∑ i, (w * kr k i) ^ 2 = x ^ 2 := by
    simp only [mul_pow, ← mul_sum, x, sq_sqrt h.pos.le]
    rfl
  rw [hs, Nat.cast_ofNat]
  have hh : 2 * 1 - 0.4 * x ^ 2 + 4 * c ≤ 0.24 + -(0.7 * N k / 2) * w ^ 2 := by
    have he : x ^ 2 = w ^ 2 * N k := by unfold x; rw [mul_pow, sq_sqrt h.pos.le]
    unfold c t
    linarith [shift_exponent x]
  refine (mul_le_mul_of_nonneg_left (exp_le_exp.mpr hh) (by norm_num :
    (0:ℝ) ≤ (1 / 2) ^ 4)).trans ?_
  rw [exp_add, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith [exp_quarter]) (exp_pos _).le

lemma Double.shift_point (h : Double k d) (v : Fin n → ℝ) (hv : dot v v = 1)
    (hw : 0 ≤ w) (hu : w ≤ π / 4) :
    |slF (kr k) v 0 0 (π / 2 - w)| ≤ 0.08 * exp (-(0.7 * N k / 2) * w ^ 2) +
        0.00002 * exp (-(0.01 * N k / 2) * w ^ 2) := by
  rcases le_total (w * √(N k)) 20 with hl | hl
  · exact (h.shift_near v hv hw hl).trans (le_add_of_nonneg_right (by positivity))
  refine (slF_le _ _ _ _ _).trans (le_trans ?_ (le_add_of_nonneg_left (by positivity)))
  rw [hv, ← exp_add]
  have hh := pow_le_pow_left₀ (by norm_num) hl 2
  rw [mul_pow, sq_sqrt h.pos.le] at hh
  have he : exp (-11) ≤ 0.00002 := (exp_small 11 (by norm_num)).trans (by norm_num)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right he (exp_pos _).le)
  rw [← exp_add, exp_le_exp]
  linarith [h.d_far hw hu]

lemma Double.plain_point (h : Double k d) (hw : 0 ≤ w) (hu : w ≤ π / 4) :
    |∏ i, cos ((π / 2 - w) * kr k i)| ≤
      (0.026 * √(N k)) ^ 4 * (w ^ 4 * exp (-(0.14 * N k / 2) * w ^ 2)) := by
  obtain ⟨J, hj, hc⟩ := exists_subset_card_eq h.odd
  let t := 0.026 * √(N k) * w
  have hpt (i : Fin n) : |cos ((π / 2 - w) * kr k i)| ≤
      (if i ∈ J then t else 1) * exp (-(if i ∈ twos k then (2 * w) ^ 2 else 0) / 2) := by
    by_cases hi : i ∈ J
    · have ho := (mem_filter.mp (hj hi)).2
      have hn : i ∉ twos k := fun ht => by rw [(mem_filter.mp ht).2] at ho; norm_num at ho
      rw [ite_eq_left hi, ite_eq_right hn, neg_zero, zero_div, exp_zero, mul_one]
      have hb := h.odd_bound hw (hj hi) 0
      rw [add_zero, abs_zero, zero_add] at hb
      exact hb.trans (by unfold t; linarith [mul_le_mul_of_nonneg_left (h.entry i) hw])
    rw [ite_eq_right hi, one_mul]
    refine (abs_cos_le _).trans (exp_le_exp.mpr ?_)
    split_ifs with ht
    · rw [show kr k i = 2 by simp [kr, (mem_filter.mp ht).2]]
      linarith [pow_le_pow_left₀ (by positivity) (two_dpi hw hu) 2]
    · linarith [sq_nonneg (dpi ((π / 2 - w) * kr k i))]
  rw [abs_prod]
  refine (prod_le_prod₀ (fun i _ => abs_nonneg _) (fun i _ => hpt i)).trans ?_
  rw [prod_mul_distrib, prod_ite_mem, univ_inter, prod_const, hc, ← exp_sum,
    ← sum_div, sum_neg_distrib, sum_ite_mem, univ_inter]
  unfold t
  rw [mul_pow, mul_assoc]
  gcongr
  linarith [h.two_sum w]

end Halfspace.Z
