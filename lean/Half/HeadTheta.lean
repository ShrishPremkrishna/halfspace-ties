import Half.Defs
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation

/-! # The folded normal density decreases on `[0, π / 2]` -/

namespace Halfspace

open Real Filter Topology

/-- `|sin (n z)| ≤ n |sin z|`. -/
lemma abs_sin_nat_mul (n : ℕ) (z : ℝ) : |sin (n * z)| ≤ n * |sin z| := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    rw [add_mul, one_mul, sin_add, add_mul, one_mul]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans ih
    · rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _)

lemma abs_sin_int_mul (n : ℤ) (z : ℝ) : |sin (n * z)| ≤ |(n : ℝ)| * |sin z| := by
  have h := abs_sin_nat_mul n.natAbs z
  rw [Nat.cast_natAbs, Int.cast_abs] at h
  refine le_trans (le_of_eq ?_) h
  rcases abs_choice (n : ℝ) with h | h <;> rw [h]
  rw [neg_mul, sin_neg, abs_neg]

/-- `|cos 2nx - cos 2ny| ≤ n² (cos 2x - cos 2y)`. -/
lemma cos_diff_le (n : ℤ) {x y : ℝ} (h : cos (2 * y) ≤ cos (2 * x)) :
    |cos (2 * n * x) - cos (2 * n * y)| ≤ (n : ℝ) ^ 2 * (cos (2 * x) - cos (2 * y)) := by
  have h1 : cos (2 * n * x) - cos (2 * n * y) = -2 * sin (n * (x + y)) * sin (n * (x - y)) := by
    rw [cos_sub_cos, show (2 * n * x + 2 * n * y) / 2 = n * (x + y) by ring, show (2 * n * x - 2 * n * y) / 2 = n * (x - y) by ring]
  have h2 : cos (2 * x) - cos (2 * y) = |2 * sin (x + y) * sin (x - y)| := by
    rw [← abs_of_nonneg (sub_nonneg.2 h), cos_sub_cos, ← abs_neg, show (2 * x + 2 * y) / 2 = x + y by ring, show (2 * x - 2 * y) / 2 = x - y by ring]
    congr 1; ring
  rw [h1, h2, abs_mul, abs_mul, abs_mul, abs_mul, abs_neg, abs_two, ← sq_abs (n : ℝ)]
  calc _ ≤ 2 * (|(n : ℝ)| * |sin (x + y)|) * (|(n : ℝ)| * |sin (x - y)|) := by
        gcongr <;> exact abs_sin_int_mul _ _
    _ = _ := by ring

/-- The folded density: a sum of cosines. -/
theorem fold_gauss {r : ℝ} (hr : 0 < r) (x : ℝ) :
    ∑' k : ℤ, exp (-(r ^ 2 * (x + k * π) ^ 2 / 2)) = √(2 / π) / r * ∑' k : ℤ, exp (-(2 * (k : ℝ) ^ 2 / r ^ 2)) * cos (2 * k * x) := by
  have hpi := pi_pos
  have ha : (0 : ℝ) < 2 / (π * r ^ 2) := by positivity
  have h := Complex.tsum_exp_neg_quadratic (a := ((2 / (π * r ^ 2) : ℝ) : ℂ)) (by rw [Complex.ofReal_re]; exact ha) (-Complex.I * ((x / π : ℝ) : ℂ))
  have e1 : ∀ k : ℤ, Complex.exp (-π / ((2 / (π * r ^ 2) : ℝ) : ℂ) * ((k : ℂ) + Complex.I * (-Complex.I * ((x / π : ℝ) : ℂ))) ^ 2)
      = ((exp (-(r ^ 2 * (x + k * π) ^ 2 / 2)) : ℝ) : ℂ) := fun k => by
    have : Complex.I * (-Complex.I * ((x / π : ℝ) : ℂ)) = ((x / π : ℝ) : ℂ) := by
      rw [← mul_assoc, mul_neg, Complex.I_mul_I]; simp
    rw [this, Complex.ofReal_exp]; congr 1
    rw [show -(π : ℂ) / ((2 / (π * r ^ 2) : ℝ) : ℂ) * ((k : ℂ) + ((x / π : ℝ) : ℂ)) ^ 2 = ((-π / (2 / (π * r ^ 2)) * (k + x / π) ^ 2 : ℝ) : ℂ) by push_cast; ring]
    congr 1; field_simp; ring
  have e2 : ∀ k : ℤ, (Complex.exp (-π * ((2 / (π * r ^ 2) : ℝ) : ℂ) * (k : ℂ) ^ 2 + 2 * π * (-Complex.I * ((x / π : ℝ) : ℂ)) * k)).re
      = exp (-(2 * (k : ℝ) ^ 2 / r ^ 2)) * cos (2 * k * x) := fun k => by
    have : -(π : ℂ) * ((2 / (π * r ^ 2) : ℝ) : ℂ) * (k : ℂ) ^ 2 + 2 * π * (-Complex.I * ((x / π : ℝ) : ℂ)) * k
        = ((-(2 * (k : ℝ) ^ 2 / r ^ 2) : ℝ) : ℂ) + ((-(2 * k * x) : ℝ) : ℂ) * Complex.I := by
      have : (π : ℂ) ≠ 0 := by exact_mod_cast hpi.ne'
      have : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
      push_cast; field_simp
    rw [this, Complex.exp_add, ← Complex.ofReal_exp, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, cos_neg]
  have hs : Summable fun k : ℤ => Complex.exp (-π * ((2 / (π * r ^ 2) : ℝ) : ℂ) * (k : ℂ) ^ 2 + 2 * π * (-Complex.I * ((x / π : ℝ) : ℂ)) * k) := by
    have := (summable_jacobiTheta₂_term_iff (-((x / π : ℝ) : ℂ)) (((2 / (π * r ^ 2) : ℝ) : ℂ) * Complex.I)).2
      (by rw [Complex.mul_I_im, Complex.ofReal_re]; exact ha)
    refine this.congr fun k => ?_
    rw [jacobiTheta₂_term]; congr 1
    have := Complex.I_sq
    linear_combination (π * ((2 / (π * r ^ 2) : ℝ) : ℂ) * k ^ 2) * this
  simp only [e1] at h
  rw [← Complex.ofReal_tsum] at h
  have hr' := congrArg Complex.re h
  rw [Complex.re_tsum hs] at hr'
  simp only [e2] at hr'
  have hroot : (1 : ℂ) / ((2 / (π * r ^ 2) : ℝ) : ℂ) ^ (1 / 2 : ℂ) = ((1 / √(2 / (π * r ^ 2)) : ℝ) : ℂ) := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_cpow ha.le, sqrt_eq_rpow]; push_cast; rfl
  rw [hroot, ← Complex.ofReal_mul, Complex.ofReal_re] at hr'
  rw [hr', ← mul_assoc]
  have h5 : √(2 / (π * r ^ 2)) = √(2 / π) / r := by
    rw [← div_div, sqrt_div (by positivity), sqrt_sq hr.le]
  have h6 : 0 < √(2 / π) := sqrt_pos.2 (by positivity)
  rw [h5, show √(2 / π) / r * (1 / (√(2 / π) / r)) = 1 by field_simp, one_mul]

lemma exp_bound {r : ℝ} (hr' : 2 ≤ 1 / r) (n : ℕ) : ((n : ℝ) + 1 + 1) ^ 2 * exp (-(2 * ((n : ℝ) + 1 + 1) ^ 2 / r ^ 2)) ≤ exp (-(2 / r ^ 2)) * (1 / 2) ^ (n + 1) := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h4 : 4 ≤ 1 / r ^ 2 := by rw [← one_div_pow]; nlinarith
  have h1 : ((n : ℝ) + 1 + 1) ^ 2 ≤ exp (2 * (n + 1)) := by
    rw [show 2 * ((n : ℝ) + 1) = (n + 1) + (n + 1) by ring, exp_add, sq]
    have := add_one_le_exp ((n : ℝ) + 1)
    gcongr
  have h2 : exp (-((n : ℝ) + 1)) ≤ (1 / 2) ^ (n + 1) := by
    have e : exp (-((n : ℝ) + 1)) = exp (-1) ^ (n + 1) := by rw [← exp_natCast_mul]; congr 1; push_cast; ring
    rw [e]
    gcongr
    rw [exp_neg, one_div]; gcongr
    linarith [add_one_le_exp (1 : ℝ)]
  calc _ ≤ exp (2 * (n + 1)) * exp (-(2 * ((n : ℝ) + 1 + 1) ^ 2 / r ^ 2)) := by gcongr
    _ = exp (2 * (n + 1) - 2 * ((n : ℝ) + 1 + 1) ^ 2 * (1 / r ^ 2)) := by rw [← exp_add]; congr 1; ring
    _ ≤ exp (-(2 / r ^ 2) + -((n : ℝ) + 1)) := by
        refine exp_le_exp.2 ?_
        rw [show 2 / r ^ 2 = 2 * (1 / r ^ 2) by ring]
        nlinarith [mul_nonneg (by positivity : 0 ≤ ((n : ℝ) + 1) * (n + 3)) (sub_nonneg.2 h4)]
    _ ≤ _ := by rw [exp_add]; gcongr

/-- The folded density decreases on `[0, π / 2]`. -/
theorem fold_gauss_mono {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1 / 2) {x y : ℝ} (h : cos (2 * y) ≤ cos (2 * x)) :
    ∑' k : ℤ, exp (-(r ^ 2 * (y + k * π) ^ 2 / 2)) ≤ ∑' k : ℤ, exp (-(r ^ 2 * (x + k * π) ^ 2 / 2)) := by
  rw [fold_gauss hr, fold_gauss hr]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hr2 : 2 ≤ 1 / r := by rw [le_div_iff₀ hr]; linarith
  set q : ℝ := exp (-(2 / r ^ 2)) with hq
  have q0 : 0 < q := exp_pos _
  have hw : HasSum (fun n : ℕ => (1 / 2 : ℝ) ^ (n + 1)) 1 := by
    have := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).mul_left (1 / 2)
    rw [show (1 / 2 : ℝ) * (1 - 1 / 2)⁻¹ = 1 by norm_num] at this
    exact this.congr_fun fun n => by rw [pow_succ]; ring
  set d := cos (2 * x) - cos (2 * y) with hd
  have d0 : 0 ≤ d := sub_nonneg.2 h
  set g : ℤ → ℝ := fun k => exp (-(2 * (k : ℝ) ^ 2 / r ^ 2)) with hg
  -- the summability of both sides
  have hG : Summable g := by
    have h := summable_pow_mul_jacobiTheta₂_term_bound 0 (T := 2 / (π * r ^ 2)) (by have := pi_pos; positivity) 0
    refine h.congr fun k => ?_
    simp only [hg, pow_zero, one_mul]; congr 1
    have := pi_pos
    field_simp; ring
  have hS : ∀ z, Summable fun k : ℤ => g k * cos (2 * k * z) := fun z =>
    hG.of_norm_bounded fun k => by
      rw [norm_mul, norm_eq_abs, norm_eq_abs, abs_of_pos (exp_pos _)]
      exact mul_le_of_le_one_right (exp_pos _).le (abs_cos_le_one _)
  rw [← sub_nonneg, ← (hS x).tsum_sub (hS y)]
  set t : ℤ → ℝ := fun k => g k * cos (2 * k * x) - g k * cos (2 * k * y) with ht
  have tb : ∀ k : ℤ, |t k| ≤ (k : ℝ) ^ 2 * g k * d := fun k => by
    have := cos_diff_le k h
    simp only [ht]
    rw [← mul_sub, abs_mul, abs_of_pos (exp_pos _)]
    calc _ ≤ g k * ((k : ℝ) ^ 2 * d) := mul_le_mul_of_nonneg_left this (exp_pos _).le
      _ = _ := by ring
  have te : ∀ k : ℤ, t (-k) = t k := fun k => by
    simp only [ht, hg, Int.cast_neg, neg_sq]
    rw [show 2 * -(k : ℝ) * x = -(2 * k * x) by ring, show 2 * -(k : ℝ) * y = -(2 * k * y) by ring, cos_neg, cos_neg]
  have t0 : t 0 = 0 := by simp [ht]
  have t1 : t 1 = q * d := by simp only [ht, hg, hq, hd, Int.cast_one, one_pow, mul_one]; ring
  have tn : ∀ n : ℕ, |t ((n : ℤ) + 1 + 1)| ≤ q * d * (1 / 2) ^ (n + 1) := fun n => by
    refine (tb _).trans ?_
    have := exp_bound hr2 n
    simp only [hg]; push_cast
    calc _ ≤ q * (1 / 2) ^ (n + 1) * d := mul_le_mul_of_nonneg_right this d0
      _ = _ := by ring
  have s2 : Summable fun n : ℕ => t ((n : ℤ) + 1 + 1) := (hw.summable.mul_left (q * d)).of_norm_bounded tn
  have s1 : Summable fun n : ℕ => t ((n : ℤ) + 1) := (summable_nat_add_iff 1).1 (by simpa using s2)
  have hpos : 0 ≤ ∑' n : ℕ, t ((n : ℤ) + 1) := by
    rw [s1.tsum_eq_zero_add]
    have h3 : -(q * d) ≤ ∑' n : ℕ, t (((n + 1 : ℕ) : ℤ) + 1) := by
      have h4 := (hw.mul_left (-(q * d))).summable.tsum_le_tsum (fun n => ?_) (by simpa using s2)
      · rwa [(hw.mul_left (-(q * d))).tsum_eq, mul_one] at h4
      · have := (abs_le.1 (tn n)).1
        linarith
    simp only [Nat.cast_zero, zero_add, t1]
    linarith
  rw [tsum_of_add_one_of_neg_add_one s1 (by simpa only [te] using s1), t0]
  simp only [te]
  linarith

/-- The folded density is finite. -/
theorem fold_gauss_summable {r : ℝ} (hr : 0 < r) (x : ℝ) : Summable fun k : ℤ => exp (-(r ^ 2 * (x + k * π) ^ 2 / 2)) := by
  have hpi := pi_pos
  have h := summable_pow_mul_jacobiTheta₂_term_bound (r ^ 2 * |x| / 2) (T := π * r ^ 2 / 2) (by positivity) 0
  refine h.of_norm_bounded fun k => ?_
  rw [norm_eq_abs, abs_of_pos (exp_pos _), pow_zero, one_mul]
  refine exp_le_exp.2 ?_
  have h1 : -(|x| * |(k : ℝ)|) ≤ x * k := by rw [← abs_mul]; exact neg_abs_le _
  push_cast
  have h2 : 0 ≤ r ^ 2 * π * (x * k + |x| * |(k : ℝ)|) := mul_nonneg (by positivity) (by linarith)
  have h3 : 0 ≤ r ^ 2 * x ^ 2 := by positivity
  nlinarith

end Halfspace
