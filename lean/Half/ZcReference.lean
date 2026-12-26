import Half.ZaBins

/-! # The first return supplies many unit entries and a lower fourth moment -/

namespace Halfspace.Z
open Real Finset X
variable {n : ℕ} {a : Fin n → ℝ} {e : Fin n} {U : ℝ}

/-- At an integer y, the line 4xy - 3y² lies below x⁴. -/
lemma reference_four (x : ℝ) (y : ℤ) :
    0.9986 * x^2 - 720 * (x-y)^2 ≤ x^4 := by
  have ht : 4*x*y - 3*(y:ℝ)^2 ≤ x^4 := by
    by_cases h : y = 0
    · rw [h, Int.cast_zero,mul_zero,zero_pow (by decide),mul_zero,sub_zero]
      positivity
    have hy : (1:ℝ) ≤ (y:ℝ)^2 := by
      have hi : 1 ≤ |y| := by have := abs_pos.mpr h; omega
      have hi' : (1:ℝ) ≤ |(y:ℝ)| := by exact_mod_cast hi
      nlinarith only [hi',sq_abs (y:ℝ)]
    linarith only [hy,sq_nonneg (x^2 - 1),sq_nonneg (x-y)]
  linarith only [ht,sq_nonneg (x + 715*(x-y)),sq_nonneg x,sq_nonneg (x-y)]

/-- Count the ones directly on the unrounded fourth moment. The polynomial
x(x-2)²(x+4) controls the contribution of every integer y at least two. -/
lemma reference_one {x : ℝ} (hx : 0 ≤ x) (y : ℤ) :
    3.98*x^2 ≤ x^4 + 3*(if y = 1 then 1 else 0) + 800*(x-y)^2 := by
  rcases (show y ≤ 0 ∨ y = 1 ∨ 2 ≤ y by omega) with hy | hy | hy
  · have hy' : (y:ℝ) ≤ 0 := by exact_mod_cast hy
    rw [ite_eq_right (by omega)]
    linarith only [mul_nonpos_of_nonneg_of_nonpos hx hy',sq_nonneg (y:ℝ),sq_nonneg x,sq_nonneg (x^2)]
  · rw [hy,ite_eq_left rfl,Int.cast_one]
    have ht : 0 ≤ (x-1)^2 * (x^2 + 2*x + 3) := by positivity
    linarith only [ht,sq_nonneg (x - 100*(x-1)),sq_nonneg (x-1)]
  · have hy' : (2:ℝ) ≤ y := by exact_mod_cast hy
    rw [ite_eq_right (by omega)]
    have ht : 0 ≤ x * (x-2)^2 * (x+4) := by positivity
    linarith only [ht,mul_le_mul_of_nonneg_left hy' hx,sq_nonneg (x - 200*(y-x))]

lemma Early.reference (h : Early a e U) : Reference a e U := by
  set R := U / π
  set k := nearest a U
  let x := fun i => R * a i
  have hR : 2990 ≤ R := by
    rw [show R = U / π from rfl,le_div_iff₀ pi_pos]
    linarith only [h.large,pi_lt_d4]
  have hR0 : 0 < R := by linarith
  have hR2 := pow_le_pow_left₀ (by norm_num) hR 2
  have hx (i) : 0 ≤ x i := mul_nonneg hR0.le (h.nn i)
  have hx2 : ∑ i, x i ^ 2 = R ^ 2 := by simp only [x,mul_pow,← mul_sum,h.unit,mul_one]
  have hx4 : ∑ i, x i ^ 4 = R ^ 2 * (R ^ 2 * ∑ i, a i ^ 4) := by
    simp only [x,mul_pow,← mul_sum]; ring
  have hlow : R ^ 2 * (∑ i, a i ^ 4) ≤ 3.3 := by
    rw [show R = U / π from rfl, div_pow,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    exact h.low
  have hd : ∑ i, (x i - kr k i)^2 ≤ 18 := by
    have he : π^2 * (∑ i, (x i - kr k i)^2) = D a U ^ 2 := by
      rw [mul_sum,D_sq_eq]
      refine sum_congr rfl fun i _ => ?_
      rw [← mul_pow,dpi,sq_abs]
      congr 1
      unfold x R kr k nearest
      field_simp
    apply le_of_mul_le_mul_left _ (show 0 < π^2 by positivity)
    rw [he]
    linarith only [pow_le_pow_left₀ (zero_le_D _ _) h.hit 2,pow_le_pow_left₀ (by norm_num) pi_gt_d2.le 2]
  refine ⟨h,?_,?_,?_⟩
  · have hm := sum_le_sum (s := univ) fun i _ => reference_one (hx i) (k i)
    have hi : ∑ i, (if k i = 1 then (1:ℝ) else 0) = (ones k).card := by simp [ones]
    rw [← mul_sum,sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,hi,hx2,hx4] at hm
    change 3.98 * R^2 ≤ R^2 * (R^2 * ∑ i, a i^4) + 3 * (ones k).card +
      800 * ∑ i, (x i - kr k i)^2 at hm
    linarith only [hm,hd,hR2,mul_le_mul_of_nonneg_left hlow (sq_nonneg R)]
  · intro i
    have hi := single_le_sum (s := univ) (f := fun j => a j ^ 4)
      (fun j _ => by positivity) (mem_univ i)
    by_contra! hn
    have hh := mul_le_mul hR2 (pow_le_pow_left₀ (by norm_num) hn.le 4) (by norm_num) (sq_nonneg R)
    linarith only [hh,hlow,mul_le_mul_of_nonneg_left hi (sq_nonneg R)]
  · have hf := sum_le_sum (s := univ) fun i _ => reference_four (x i) (k i)
    rw [sum_sub_distrib,← mul_sum,← mul_sum,hx2,hx4] at hf
    change 0.9986 * R^2 - 720 * ∑ i, (x i - kr k i)^2 ≤ R^2 * (R^2 * ∑ i, a i^4) at hf
    have high : 0.997 ≤ R^2 * ∑ i, a i^4 := by
      apply le_of_mul_le_mul_left _ (sq_pos_of_pos hR0)
      linarith only [hf,hd,hR2]
    rwa [show R = U / π from rfl,div_pow,div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at high

end Halfspace.Z
