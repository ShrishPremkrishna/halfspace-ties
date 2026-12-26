import Half.Szarek
import Half.Majorant

/-! # Szarek's inequality for rounding errors -/

namespace Halfspace

open Real Finset

variable {n : ℕ}

/-- The even case for short `w`: the excess is exactly `(E H)² / |w|² - 1/2`. -/
theorem Delta_small (w : Fin n → ℝ) (h0 : dot w w ≠ 0) (h : dot w w ≤ 1 / 2) :
    Delta 0 w = (Ex fun x => H 0 (lin w x)) ^ 2 / dot w w - 1 / 2 := by
  set S := dot w w with hS
  have S0 : 0 < S := lt_of_le_of_ne (dot_self_nonneg w) (Ne.symm h0)
  set X := Ex fun x => H 0 (lin w x) with hX
  have h2 : Ex (fun x => sd 0 (lin w x) ^ 2) = S + 1 - 2 * X := by
    have e : ∀ x, sd 0 (lin w x) ^ 2 = lin w x ^ 2 + 1 - 2 * H 0 (lin w x) := fun x => by rw [H_zero_eq]; ring
    rw [Ex_congr e, Ex_sub, Ex_add, Ex_sq, Ex_const, Ex_mul_left]
  have h3 : S ≤ X := by
    refine le_trans ?_ ((szarek w).trans (Ex_mono fun x => H_ge_abs _))
    rw [← hS, ← sqrt_div S0.le]
    refine le_sqrt_of_sq_le ?_
    nlinarith
  simp only [Delta, ite_true]
  rw [h2, ← hX, ← hS, max_eq_left (by linarith)]
  field_simp; ring

theorem even_small (w : Fin n → ℝ) (h0 : dot w w ≠ 0) (h : dot w w ≤ 1 / 2) :
    (Ex fun x => |lin w x|) ^ 2 / dot w w - 1 / 2 ≤ Delta 0 w := by
  rw [Delta_small w h0 h]
  exact sub_le_sub_right (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (Ex_nonneg fun x => abs_nonneg _) (Ex_mono fun x => H_ge_abs _) 2) (dot_self_nonneg w)) _

theorem Ex_cos_pi (w : Fin n → ℝ) (r : ℝ) : Ex (fun x => cos (r * lin w x)) = ∏ i, cos (r * w i) := by
  have := Ex_cos (r • w) 0
  simpa [lin_smul] using this

/-- The majorant, in expectation; `e = 1` for the even, `e = -1` for the odd integers. -/
theorem maj_mean (w : Fin n → ℝ) (p : Fin 2) (e : ℝ) (h : ∀ y, sd p y ^ 2 ≤ (1 - e * cos (π * y)) / 2 - sin (π * y) ^ 2 / 7) :
    Ex (fun x => sd p (lin w x) ^ 2) ≤ (1 - e * ∏ i, cos (π * w i)) / 2 - (1 - ∏ i, cos (2 * π * w i)) / 14 := by
  refine (Ex_mono fun x => h (lin w x)).trans (le_of_eq ?_)
  have e1 : ∀ x, (1 - e * cos (π * lin w x)) / 2 - sin (π * lin w x) ^ 2 / 7
      = (1 / 2 - 1 / 14) - e / 2 * cos (π * lin w x) + 1 / 14 * cos (2 * π * lin w x) := fun x => by
    have : cos (2 * π * lin w x) = 1 - 2 * sin (π * lin w x) ^ 2 := by rw [mul_assoc, cos_two_mul, sin_sq]; ring
    rw [this]; ring
  rw [Ex_congr e1, Ex_add, Ex_sub, Ex_const, Ex_mul_left, Ex_mul_left, Ex_cos_pi, Ex_cos_pi]; ring

theorem odd_all (w : Fin n → ℝ) :
    (∏ i, cos (π * w i)) / 2 + (1 - ∏ i, cos (2 * π * w i)) / 14 ≤ 1 / 2 - Ex fun x => sd 1 (lin w x) ^ 2 := by
  have := maj_mean w 1 1 fun y => by
    have h1 := majorant (y - 2 * round (y / 2)) (by
      have h1 := sd_le_one 1 y
      simpa only [sd, one_ne_zero, ite_false] using h1)
    have e : π * (y - 2 * round (y / 2)) = π * y - round (y / 2) * (2 * π) := by ring
    rw [e, cos_sub_int_mul_two_pi, sin_sub_int_mul_two_pi] at h1
    simp only [sd, one_ne_zero, ite_false, sq_abs, one_mul]; exact h1
  linarith

theorem even_all (w : Fin n → ℝ) :
    (1 - ∏ i, cos (2 * π * w i)) / 14 - (∏ i, cos (π * w i)) / 2 ≤ 1 / 2 - Ex fun x => sd 0 (lin w x) ^ 2 := by
  have := maj_mean w 0 (-1) fun y => by
    have h1 := majorant (y - (2 * ⌊y / 2⌋ + 1)) (by
      have h1 := sd_le_one 0 y
      simpa only [sd, ite_true] using h1)
    have e : π * (y - (2 * ⌊y / 2⌋ + 1)) = (π * y - π) - ⌊y / 2⌋ * (2 * π) := by ring
    rw [e, cos_sub_int_mul_two_pi, sin_sub_int_mul_two_pi, cos_sub_pi, sin_sub_pi, neg_sq] at h1
    simp only [sd, ite_true, sq_abs]; linarith
  linarith

/-! ## Numbers -/

theorem cos_pi_nonneg {y : ℝ} (h : |y| ≤ 1 / 2) : 0 ≤ cos (π * y) := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  exact cos_nonneg_of_mem_Icc ⟨by nlinarith [pi_pos], by nlinarith [pi_pos]⟩

theorem four_sq_le {y : ℝ} (h : |y| ≤ 1 / 2) : 4 * y ^ 2 ≤ sin (π * y) ^ 2 := by
  have h1 := mul_le_sin (x := π * |y|) (by positivity) (by nlinarith [pi_pos])
  have e : 2 / π * (π * |y|) = 2 * |y| := by field_simp
  rw [e] at h1
  have h2 := pow_le_pow_left₀ (by positivity) h1 2
  have e2 : sin (π * |y|) ^ 2 = sin (π * y) ^ 2 := by
    rcases abs_choice y with h | h <;> rw [h]
    rw [mul_neg, sin_neg, neg_sq]
  rw [e2, mul_pow, sq_abs] at h2; linarith

theorem seven_sq_le {y : ℝ} (h : |y| ≤ 1 / 4) : 7 * y ^ 2 ≤ sin (π * y) ^ 2 := by
  rcases (abs_nonneg y).eq_or_lt with h0 | h0
  · have : y = 0 := abs_eq_zero.1 h0.symm
    simp [this]
  have h1 := (sin_gt_sub_cube (x := π * |y|) (by positivity)).le
  have hx : π * |y| ≤ 0.7875 := by nlinarith [pi_lt_d2, pi_pos]
  have h3 : 0.89 * (π * |y|) ≤ sin (π * |y|) := by
    have : 0 < π * |y| := by positivity
    have h4 : (π * |y|) ^ 2 ≤ 0.7875 ^ 2 := pow_le_pow_left₀ this.le hx 2
    nlinarith
  have h2 := pow_le_pow_left₀ (by positivity) h3 2
  have e2 : sin (π * |y|) ^ 2 = sin (π * y) ^ 2 := by
    rcases abs_choice y with h | h <;> rw [h]
    rw [mul_neg, sin_neg, neg_sq]
  rw [e2, mul_pow, mul_pow, sq_abs] at h2
  have h5 : 3.14 ^ 2 ≤ π ^ 2 := pow_le_pow_left₀ (by norm_num) pi_gt_d2.le 2
  nlinarith [sq_nonneg y]

theorem cos_double (y : ℝ) : cos (2 * π * y) = 1 - 2 * sin (π * y) ^ 2 := by rw [mul_assoc, cos_two_mul, sin_sq]; ring

/-- Where `sin² ≤ 1/2`, the entry is at most `1/4`. -/
theorem small_of_sin {y : ℝ} (h : |y| ≤ 1 / 2) (hs : sin (π * y) ^ 2 ≤ 1 / 2) : |y| ≤ 1 / 4 := by
  by_contra hc
  push Not at hc
  have h1 := cos_neg_of_pi_div_two_lt_of_lt (x := 2 * π * |y|) (by nlinarith [pi_pos]) (by nlinarith [pi_pos])
  have e : cos (2 * π * |y|) = cos (2 * π * y) := by
    rcases abs_choice y with h | h <;> rw [h]
    rw [mul_neg, cos_neg]
  rw [e, cos_double] at h1; linarith

/-- The distance to `± 1/2`, for the big entries. -/
theorem cos_near (y : ℝ) : cos (π * y) = sin (π * (1 / 2 - |y|)) := by
  rw [show π * (1 / 2 - |y|) = π / 2 - π * |y| by ring, sin_pi_div_two_sub]
  rcases abs_choice y with h | h <;> rw [h]
  rw [mul_neg, cos_neg]

theorem c1_nonneg {w : Fin n → ℝ} (h : ∀ i, |w i| ≤ 1 / 2) : 0 ≤ ∏ i, cos (π * w i) := prod_nonneg fun i _ => cos_pi_nonneg (h i)

theorem c1_le {w : Fin n → ℝ} (h : ∀ i, |w i| ≤ 1 / 2) (hσ : 1 / 2 ≤ dot w w) : ∏ i, cos (π * w i) ≤ 0.0849 := by
  have h1 : ∏ i, cos (π * w i) ≤ exp (-(π ^ 2 * dot w w / 2)) := by
    have e : exp (-(π ^ 2 * dot w w / 2)) = ∏ i, exp (-(π * w i) ^ 2 / 2) := by
      rw [← exp_sum, dot_self_eq]; congr 1; rw [mul_sum, sum_div, ← sum_neg_distrib]; exact sum_congr rfl fun i _ => by ring
    rw [e]
    refine prod_le_prod₀ (fun i _ => cos_pi_nonneg (h i)) fun i _ => ?_
    have h2 : |π * w i| ≤ π / 2 := by rw [abs_mul, abs_of_pos pi_pos]; nlinarith [h i, pi_pos]
    have := (le_abs_self _).trans (abs_cos_le (π * w i))
    rwa [dpi_eq h2, sq_abs] at this
  refine h1.trans ?_
  have hπ : 9.869 ≤ π ^ 2 := by nlinarith [pi_gt_d4]
  have h2 : (2.46725 : ℝ) ≤ π ^ 2 * dot w w / 2 := by nlinarith
  have h3 : (11.7786 : ℝ) ≤ exp 2.46725 := by
    have h4 := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 0.46725 by norm_num) 5
    have h5 : (2.7182818283 : ℝ) ^ 2 ≤ exp 1 ^ 2 := pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le 2
    have h6 : exp 2.46725 = exp 1 ^ 2 * exp 0.46725 := by rw [← exp_natCast_mul, ← exp_add]; norm_num
    rw [h6]
    simp only [sum_range_succ, sum_range_zero, Nat.factorial] at h4
    norm_num at h4 h5 ⊢
    have h7 : 0 < exp (1869 / 4000 : ℝ) := exp_pos _
    nlinarith
  rw [exp_neg, inv_le_comm₀ (exp_pos _) (by norm_num)]
  refine le_trans ?_ (h3.trans (exp_le_exp.2 h2))
  norm_num

/-- `∑ min (sin² , cos²)`: the size of the distance from `w` to the vectors with entries `0`, `± 1/2`. -/
noncomputable def halfDist (w : Fin n → ℝ) : ℝ := ∑ i, min (sin (π * w i) ^ 2) (cos (π * w i) ^ 2)

theorem min_nonneg' (y : ℝ) : 0 ≤ min (sin (π * y) ^ 2) (cos (π * y) ^ 2) := le_min (sq_nonneg _) (sq_nonneg _)

theorem halfDist_nonneg (w : Fin n → ℝ) : 0 ≤ halfDist w := sum_nonneg fun _ _ => min_nonneg' _

theorem abs_cos_double (y : ℝ) : |cos (2 * π * y)| = 1 - 2 * min (sin (π * y) ^ 2) (cos (π * y) ^ 2) := by
  have h := sin_sq_add_cos_sq (π * y)
  rw [cos_double]
  rcases le_total (sin (π * y) ^ 2) (cos (π * y) ^ 2) with h1 | h1
  · rw [min_eq_left h1, abs_of_nonneg (by linarith)]
  · rw [min_eq_right h1, abs_of_nonpos (by linarith)]; linarith

theorem c2_mul_le (w : Fin n → ℝ) : (∏ i, cos (2 * π * w i)) * (1 + 2 * halfDist w + 2 * halfDist w ^ 2) ≤ 1 := by
  have h0 := halfDist_nonneg w
  have h1 : ∏ i, cos (2 * π * w i) ≤ exp (-(2 * halfDist w)) := by
    refine (le_abs_self _).trans ?_
    rw [abs_prod, halfDist, mul_sum, ← sum_neg_distrib, exp_sum]
    refine prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => ?_
    rw [abs_cos_double]
    have := add_one_le_exp (-(2 * min (sin (π * w i) ^ 2) (cos (π * w i) ^ 2))); linarith
  have h2 := quadratic_le_exp_of_nonneg (show 0 ≤ 2 * halfDist w by positivity)
  have h3 : 0 < 1 + 2 * halfDist w + 2 * halfDist w ^ 2 := by positivity
  calc _ ≤ exp (-(2 * halfDist w)) * exp (2 * halfDist w) := mul_le_mul h1 (by linarith) h3.le (exp_pos _).le
    _ = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]

theorem prod_le_sub {f : Fin n → ℝ} (h0 : ∀ i, 0 ≤ f i) (h1 : ∀ i, f i ≤ 1) (s : Finset (Fin n)) : ∏ i, f i ≤ ∏ i ∈ s, f i := by
  rw [← prod_sdiff (subset_univ s)]
  exact mul_le_of_le_one_left (prod_nonneg fun i _ => h0 i) (prod_le_one₀ (fun i _ => h0 i) fun i _ => h1 i)

/-- The big entries. -/
noncomputable def bigs (w : Fin n → ℝ) : Finset (Fin n) := {i | 1 / 2 < sin (π * w i) ^ 2}

theorem mem_bigs {w : Fin n → ℝ} {i : Fin n} : i ∈ bigs w ↔ 1 / 2 < sin (π * w i) ^ 2 := by simp [bigs]

theorem min_big {w : Fin n → ℝ} {i : Fin n} (h : i ∈ bigs w) : min (sin (π * w i) ^ 2) (cos (π * w i) ^ 2) = cos (π * w i) ^ 2 := by
  rw [mem_bigs] at h; exact min_eq_right (by linarith [sin_sq_add_cos_sq (π * w i)])

theorem min_small {w : Fin n → ℝ} {i : Fin n} (h : i ∉ bigs w) : min (sin (π * w i) ^ 2) (cos (π * w i) ^ 2) = sin (π * w i) ^ 2 := by
  rw [mem_bigs, not_lt] at h; exact min_eq_left (by linarith [sin_sq_add_cos_sq (π * w i)])

theorem two_num {a b x : ℝ} (a0 : 0 ≤ a) (a1 : a ≤ 1 / 4) (b0 : 0 ≤ b) (b1 : b ≤ 1 / 4) (x0 : 0 ≤ x) (x1 : x ≤ 1 / 2)
    (h : 1 / 2 ≤ (1 / 2 - a) ^ 2 + (1 / 2 - b) ^ 2 + x / 7) : (π * a) * (π * b) ≤ 0.15 * x := by
  have h7 : 3 / 4 * (a + b) ≤ x / 7 := by nlinarith
  have h9 : (π * a) * (π * b) ≤ 9.9225 * (a * b) := by
    have : π ^ 2 ≤ 9.9225 := by nlinarith [pi_lt_d2, pi_pos]
    have h8 := mul_le_mul_of_nonneg_right this (mul_nonneg a0 b0)
    linarith
  have h10 : a * b ≤ (a + b) ^ 2 / 4 := by nlinarith [sq_nonneg (a - b)]
  have h11 : (a + b) ^ 2 ≤ (x / 5) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have h12 : x ^ 2 ≤ x / 2 := by nlinarith
  norm_num at h9 ⊢; linarith

theorem three_num {p q r x : ℝ} (x1 : x ≤ 1 / 2) (h : p ^ 2 + (q ^ 2 + r ^ 2) ≤ x) :
    p * (q * r) ≤ 0.15 * x := by
  have x0 : 0 ≤ x := le_trans (by positivity) h
  have amgm : ∀ {P Q R : ℝ}, 0 ≤ P → 0 ≤ Q → 0 ≤ R → 27 * (P * (Q * R)) ≤ (P + (Q + R)) ^ 3 := fun {P Q R} hP hQ hR => by
    nlinarith [mul_nonneg hP (sq_nonneg (Q - R)), mul_nonneg hQ (sq_nonneg (P - R)), mul_nonneg hR (sq_nonneg (P - Q)),
      mul_nonneg (add_nonneg hP (add_nonneg hQ hR)) (add_nonneg (sq_nonneg (P - Q)) (add_nonneg (sq_nonneg (Q - R)) (sq_nonneg (P - R))))]
  have h7 := amgm (sq_nonneg p) (sq_nonneg q) (sq_nonneg r)
  have h8 : (p ^ 2 + (q ^ 2 + r ^ 2)) ^ 3 ≤ x ^ 3 := pow_le_pow_left₀ (by positivity) h 3
  have h9 : x ^ 3 ≤ x ^ 2 / 2 := by nlinarith [sq_nonneg x]
  refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
  have e : (p * (q * r)) ^ 2 = p ^ 2 * (q ^ 2 * r ^ 2) := by ring
  have e2 : (0.15 * x) ^ 2 = 0.0225 * x ^ 2 := by norm_num; ring
  rw [e, e2]; norm_num; linarith [sq_nonneg x]

theorem even_large (w : Fin n → ℝ) (h : ∀ i, |w i| ≤ 1 / 2) (hσ : 1 / 2 ≤ dot w w) :
    min 0.0004 (0.01 * halfDist w) ≤ (1 - ∏ i, cos (2 * π * w i)) / 14 - (∏ i, cos (π * w i)) / 2 := by
  set x := halfDist w with hx
  have x0 : 0 ≤ x := halfDist_nonneg w
  set c1 := ∏ i, cos (π * w i) with hc1
  set c2 := ∏ i, cos (2 * π * w i) with hc2
  have h1 : c1 ≤ 0.0849 := c1_le h hσ
  by_cases hc : c2 ≤ 0.4
  · refine (min_le_left _ _).trans ?_
    norm_num at h1 hc ⊢; linarith
  push Not at hc
  refine (min_le_right _ _).trans ?_
  have h2 := c2_mul_le w
  rw [← hx, ← hc2] at h2
  have x1 : x ≤ 1 / 2 := by
    by_contra h3; push Not at h3
    norm_num at hc; nlinarith
  have h3 : 1.2 * x ≤ 1 - c2 := by
    have h4 : 0 < 1 + 2 * x + 2 * x ^ 2 := by positivity
    have h5 : (1 - 1.2 * x) * (1 + 2 * x + 2 * x ^ 2) ≥ 1 := by norm_num; nlinarith [mul_nonneg x0 (sub_nonneg.2 x1), mul_nonneg (mul_nonneg x0 x0) (sub_nonneg.2 x1)]
    by_contra h6; push Not at h6
    have : 1 - 1.2 * x < c2 := by linarith
    nlinarith
  suffices h4 : c1 ≤ 0.15 * x by norm_num at h3 h4 ⊢; linarith
  have f0 : ∀ i, 0 ≤ cos (π * w i) := fun i => cos_pi_nonneg (h i)
  have f1 : ∀ i, cos (π * w i) ≤ 1 := fun i => cos_le_one _
  set A := bigs w with hA
  have hsm : ∑ i ∈ Aᶜ, w i ^ 2 ≤ x / 7 := by
    have h5 : ∑ i ∈ Aᶜ, 7 * w i ^ 2 ≤ ∑ i ∈ Aᶜ, min (sin (π * w i) ^ 2) (cos (π * w i) ^ 2) := sum_le_sum fun i hi => by
      have hi' := mem_compl.1 hi
      rw [min_small hi']; rw [mem_bigs, not_lt] at hi'
      exact seven_sq_le (small_of_sin (h i) hi')
    have h6 := h5.trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => min_nonneg' (w i))
    rw [← mul_sum] at h6
    change 7 * _ ≤ x at h6; linarith
  have hsum : ∑ i ∈ A, w i ^ 2 + ∑ i ∈ Aᶜ, w i ^ 2 = dot w w := by rw [dot_self_eq]; exact sum_add_sum_compl _ _
  have hle : ∑ i ∈ A, w i ^ 2 ≤ #A * (1 / 4) := by
    rw [← nsmul_eq_mul]; refine sum_le_card_nsmul _ _ _ fun i _ => ?_
    have := pow_le_pow_left₀ (abs_nonneg _) (h i) 2
    rw [sq_abs] at this; norm_num at this ⊢; exact this
  have hcard : 2 ≤ #A := by
    by_contra h5; push Not at h5
    have : (#A : ℝ) ≤ 1 := by exact_mod_cast Nat.le_of_lt_succ h5
    linarith
  rcases hcard.eq_or_lt with h5 | h5
  · obtain ⟨i, j, hij, e⟩ := card_eq_two.1 h5.symm
    have h6 := prod_le_sub f0 f1 A
    rw [e, prod_pair hij, cos_near (w i), cos_near (w j)] at h6
    have hsA : ∑ i ∈ A, w i ^ 2 = w i ^ 2 + w j ^ 2 := by rw [e, sum_pair hij]
    rw [hsA] at hsum
    have q : ∀ i ∈ A, 0 ≤ 1 / 2 - |w i| ∧ 1 / 2 - |w i| ≤ 1 / 4 := fun i hi => by
      refine ⟨by linarith [h i], ?_⟩
      by_contra h7; push Not at h7
      have h8 : |w i| ≤ 1 / 4 := by linarith
      have h9 : |sin (π * w i)| ≤ sin (π / 4) := by
        have e1 : |sin (π * w i)| = sin (π * |w i|) := by
          rw [← abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi (x := π * |w i|) (by positivity) (by nlinarith [pi_pos]))]
          rcases abs_choice (w i) with h | h <;> rw [h]
          rw [mul_neg, sin_neg, abs_neg]
        rw [e1]; exact sin_le_sin_of_le_of_le_pi_div_two (by nlinarith [pi_pos, abs_nonneg (w i)]) (by linarith [pi_pos]) (by nlinarith [pi_pos])
      have h10 := pow_le_pow_left₀ (abs_nonneg _) h9 2
      rw [sq_abs, sin_pi_div_four, div_pow, sq_sqrt (by norm_num)] at h10
      have := mem_bigs.1 hi; norm_num at h10 this; linarith
    obtain ⟨a0, a1⟩ := q i (by rw [e]; simp)
    obtain ⟨b0, b1⟩ := q j (by rw [e]; simp)
    have ei : w i ^ 2 = (1 / 2 - (1 / 2 - |w i|)) ^ 2 := by rw [sub_sub_cancel, sq_abs]
    have ej : w j ^ 2 = (1 / 2 - (1 / 2 - |w j|)) ^ 2 := by rw [sub_sub_cancel, sq_abs]
    rw [ei, ej] at hsum
    set a := 1 / 2 - |w i|
    set b := 1 / 2 - |w j|
    exact (h6.trans (mul_le_mul (sin_le (by positivity)) (sin_le (by positivity)) (sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith [pi_pos])) (by positivity))).trans
      (two_num a0 a1 b0 b1 x0 x1 (by linarith))
  · obtain ⟨i, hi, j, hj, k, hk, hij, hik, hjk⟩ := two_lt_card.1 h5
    have hs3 : ({i, j, k} : Finset (Fin n)) ⊆ A := by
      intro l hl; simp only [mem_insert, mem_singleton] at hl; rcases hl with rfl | rfl | rfl <;> assumption
    have h6 := prod_le_sub f0 f1 {i, j, k}
    have h7 : ∑ l ∈ ({i, j, k} : Finset (Fin n)), cos (π * w l) ^ 2 ≤ x := by
      refine le_trans (le_of_eq (sum_congr rfl fun l hl => (min_big (hs3 hl)).symm)) (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun l _ _ => min_nonneg' _)
    have ni : i ∉ ({j, k} : Finset (Fin n)) := by simp [hij, hik]
    rw [prod_insert ni, prod_pair hjk] at h6
    rw [sum_insert ni, sum_pair hjk] at h7
    exact h6.trans (three_num x1 h7)

/-! ## The vector of halves near `w` -/

/-- `w` rounded to `0` or `± 1/2`. -/
noncomputable def halves (w : Fin n → ℝ) : Fin n → ℝ := fun i => if i ∈ bigs w then (if 0 ≤ w i then 1 / 2 else -(1 / 2)) else 0

theorem isHalf_halves (w : Fin n → ℝ) : IsHalf (bigs w) (halves w) := by
  refine ⟨fun i hi => ?_, fun i hi => by simp [halves, hi]⟩
  simp only [halves, hi, ite_true]; split_ifs <;> simp

theorem halves_near {w : Fin n → ℝ} (h : ∀ i, |w i| ≤ 1 / 2) : dot (w - halves w) (w - halves w) ≤ halfDist w / 4 := by
  rw [dot_self_eq, halfDist, sum_div]
  refine sum_le_sum fun i _ => ?_
  rw [Pi.sub_apply]
  by_cases hi : i ∈ bigs w
  · rw [min_big hi, cos_near (w i)]
    have h1 : |(1 / 2 - |w i|)| ≤ 1 / 2 := abs_le.2 ⟨by linarith [h i], by linarith [abs_nonneg (w i)]⟩
    have h2 := four_sq_le h1
    have h3 : (w i - halves w i) ^ 2 = (1 / 2 - |w i|) ^ 2 := by
      simp only [halves, hi, ite_true]
      split_ifs with h4
      · rw [abs_of_nonneg h4]; ring
      · rw [abs_of_neg (not_le.1 h4)]; ring
    rw [h3]; linarith
  · rw [min_small hi]
    have := four_sq_le (h i)
    simp only [halves, hi, ite_false, sub_zero]; linarith

/-- If the product of the `cos (2 π w i)` is positive, the number of big entries is even. -/
theorem even_bigs {w : Fin n → ℝ} (h : 0 < ∏ i, cos (2 * π * w i)) : Even (#(bigs w)) := by
  have e : ∏ i, cos (2 * π * w i) = (-1) ^ #(bigs w) * ∏ i, |cos (2 * π * w i)| := by
    have h1 : ∀ i, cos (2 * π * w i) = (if i ∈ bigs w then -1 else 1) * |cos (2 * π * w i)| := fun i => by
      split_ifs with hi
      · rw [abs_of_nonpos]; · ring
        rw [cos_double]; linarith [mem_bigs.1 hi]
      · rw [abs_of_nonneg]; · ring
        rw [mem_bigs, not_lt] at hi; rw [cos_double]; linarith
    rw [prod_congr rfl fun i _ => h1 i, prod_mul_distrib, prod_ite_mem, univ_inter, prod_const]
  by_contra hc
  rw [Nat.not_even_iff_odd] at hc
  rw [e, hc.neg_one_pow] at h
  linarith [prod_nonneg fun i (_ : i ∈ univ) => abs_nonneg (cos (2 * π * w i))]

theorem one_sub_sum_le {f : Fin n → ℝ} (h0 : ∀ i, 0 ≤ f i) (h1 : ∀ i, f i ≤ 1) (s : Finset (Fin n)) : 1 - ∑ i ∈ s, f i ≤ ∏ i ∈ s, (1 - f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [sum_insert hi, prod_insert hi]
    have h2 : ∏ j ∈ s, (1 - f j) ≤ 1 := prod_le_one₀ (fun j _ => by linarith [h1 j]) fun j _ => by linarith [h0 j]
    nlinarith [h0 i, h1 i]

/-- Two halves are half a pair. -/
theorem IsHalf.pair {A : Finset (Fin n)} {v : Fin n → ℝ} (h : IsHalf A v) (h2 : #A = 2) : ∃ u, IsPair u ∧ v = (1 / 2 : ℝ) • u := by
  obtain ⟨i, j, hij, rfl⟩ := card_eq_two.1 h2
  have two : ∀ y : ℝ, y = 1 / 2 ∨ y = -(1 / 2) → 2 * y = 1 ∨ 2 * y = -1 := by rintro y (rfl | rfl) <;> norm_num
  refine ⟨fun l => (if l = i then 2 * v i else 0) + (if l = j then 2 * v j else 0),
    ⟨i, j, _, _, hij, two _ (h.1 i (by simp)), two _ (h.1 j (by simp)), rfl⟩, ?_⟩
  funext l
  by_cases h1 : l = i
  · subst h1; simp [hij]
  by_cases h3 : l = j
  · subst h3; simp [h1]
  · have := h.2 l (by simp [h1, h3]); simp [h1, h3, this]

/-- Near equality in Szarek's inequality, `w` is near a multiple of a pair. -/
theorem caseI_of_stable {w : Fin n → ℝ} {η : ℝ} (hη : 0 < η) (h0 : 0 < dot w w) (hσ : dot w w ≤ 1 / 2) {i j : Fin n} (hij : i ≠ j)
    (hi : 1 / 2 - η ^ 2 / 8 ≤ w i ^ 2 / dot w w) (hj : 1 / 2 - η ^ 2 / 8 ≤ w j ^ 2 / dot w w) : CaseI η 0 w := by
  set S := dot w w with hS
  set t := √(S / 2) with ht
  have t2 : t ^ 2 = S / 2 := sq_sqrt (by positivity)
  have t0 : 0 < t := sqrt_pos.2 (by positivity)
  have sg' : ∀ y : ℝ, ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ y * s = |y| := fun y => by
    rcases le_total 0 y with h | h
    · exact ⟨1, Or.inl rfl, by rw [abs_of_nonneg h, mul_one]⟩
    · exact ⟨-1, Or.inr rfl, by rw [abs_of_nonpos h]; ring⟩
  obtain ⟨s, hs, es⟩ := sg' (w i)
  obtain ⟨s', hs', es'⟩ := sg' (w j)
  set u : Fin n → ℝ := fun l => (if l = i then s else 0) + (if l = j then s' else 0) with hu
  have hp : IsPair u := ⟨i, j, s, s', hij, hs, hs', rfl⟩
  have low : ∀ l, 1 / 2 - η ^ 2 / 8 ≤ w l ^ 2 / S → S * (1 - η ^ 2 / 4) ≤ 2 * t * |w l| := fun l hl => by
    rw [le_div_iff₀ h0] at hl
    by_cases hc : t ≤ |w l|
    · have : t * t ≤ t * |w l| := mul_le_mul_of_nonneg_left hc t0.le
      nlinarith [mul_nonneg h0.le (sq_nonneg η)]
    · push Not at hc
      have : |w l| * |w l| ≤ t * |w l| := mul_le_mul_of_nonneg_right hc.le (abs_nonneg _)
      rw [abs_mul_abs_self] at this; nlinarith
  refine ⟨rfl, u, t, hp, t0, ?_, ?_⟩
  · have : t ≤ 1 / 2 := abs_le_of_sq_le_sq' (by rw [t2]; linarith) (by norm_num) |>.2
    linarith
  · rw [dot_sub_self, dot_smul_right, dot_smul_left, dot_smul_right, hp.dot_self, hu, dot_pair, es, es', ← hS, mul_pow, t2]
    have := low i hi
    have := low j hj
    nlinarith

theorem trichotomy (η : ℝ) (hη : 0 < η) : ∃ c > 0, ∀ (n : ℕ) (p : Fin 2) (w : Fin n → ℝ), (∀ i, |w i| ≤ 1 / 2) →
    (p = 0 → w ≠ 0) → c ≤ Delta p w ∨ CaseI η p w ∨ CaseII η p w := by
  obtain ⟨c1, c10, hst⟩ := szarek_stable (η ^ 2 / 8) (by positivity)
  set c := min c1 (min 0.0003 (η ^ 2 / 100)) with hc
  have c0 : 0 < c := by positivity
  have h1 : c ≤ c1 := min_le_left _ _
  have h2 : c ≤ 0.0003 := (min_le_right _ _).trans (min_le_left _ _)
  have h3 : c ≤ η ^ 2 / 100 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨c, c0, fun n p w hw hne => ?_⟩
  by_cases hΔ : c ≤ Delta p w
  · exact Or.inl hΔ
  refine Or.inr ?_
  push Not at hΔ
  have x0 := halfDist_nonneg w
  have near := halves_near hw
  -- the last step, common to both parities
  have fin : halfDist w ≤ η ^ 2 → Even #(bigs w) → 1 ≤ #(bigs w) → CaseI η p w ∨ CaseII η p w := fun hx he h1 => by
    have h2 : 2 ≤ #(bigs w) := by obtain ⟨r, hr⟩ := he; omega
    by_cases h4 : p = 0 ∧ #(bigs w) = 2
    · obtain ⟨u, hu, e⟩ := (isHalf_halves w).pair h4.2
      rw [e] at near
      exact Or.inl ⟨h4.1, u, 1 / 2, hu, by norm_num, by linarith, near.trans (by linarith [mul_pow η (1 / 2) 2])⟩
    · refine Or.inr ⟨bigs w, halves w, isHalf_halves w, he, h2, fun hp => ?_, near.trans (by nlinarith)⟩
      have : #(bigs w) ≠ 2 := fun h => h4 ⟨hp, h⟩
      obtain ⟨r, hr⟩ := he; omega
  fin_cases p
  · have hw0 := hne rfl
    have S0 : 0 < dot w w := lt_of_le_of_ne (dot_self_nonneg w) fun h => hw0 ((dot_self_eq_zero w).1 h.symm)
    change Delta 0 w < c at hΔ
    by_cases hσ : dot w w ≤ 1 / 2
    · refine Or.inl ?_
      have h4 := (even_small w S0.ne' hσ).trans_lt hΔ
      set r := (√(dot w w))⁻¹ with hr
      have r0 : 0 < r := inv_pos.2 (sqrt_pos.2 S0)
      have r2 : r ^ 2 = (dot w w)⁻¹ := by rw [hr, inv_pow, sq_sqrt S0.le]
      have hv : dot (r • w) (r • w) = 1 := by rw [dot_smul_left, dot_smul_right, ← mul_assoc, ← sq, r2, inv_mul_cancel₀ S0.ne']
      have hm : Ex (fun x => |lin (r • w) x|) ^ 2 ≤ 1 / 2 + c1 := by
        simp only [lin_smul, abs_mul, abs_of_pos r0, Ex_mul_left]
        rw [mul_pow, r2, ← div_eq_inv_mul]; linarith
      have hm2 : Ex (fun x => |lin (r • w) x|) ≤ 1 / √2 + c1 := by
        refine (abs_le_of_sq_le_sq' (hm.trans ?_) (by positivity)).2
        have e1 : (1 / √2) ^ 2 = 1 / 2 := by rw [div_pow, sq_sqrt (by norm_num)]; norm_num
        have e2 : 1 / 2 ≤ 1 / √2 := by
          refine one_div_le_one_div_of_le (by positivity) ?_
          rw [sqrt_le_left (by norm_num)]; norm_num
        nlinarith
      obtain ⟨i, j, hij, hi, hj⟩ := hst n (r • w) hv hm2
      have e : ∀ i, (r • w) i ^ 2 = w i ^ 2 / dot w w := fun i => by rw [Pi.smul_apply, smul_eq_mul, mul_pow, r2, ← div_eq_inv_mul]
      rw [e] at hi hj
      exact caseI_of_stable hη S0 hσ hij (by linarith [(abs_le.1 hi).1]) (by linarith [(abs_le.1 hj).1])
    · push Not at hσ
      have h4 : (1 - ∏ i, cos (2 * π * w i)) / 14 - (∏ i, cos (π * w i)) / 2 < c := by
        refine (even_all w).trans_lt (lt_of_le_of_lt ?_ hΔ)
        simp only [Delta, ite_true]
        have : 0 ≤ (max (Ex (fun x => H 0 (lin w x)) - dot w w) 0) ^ 2 / dot w w := by positivity
        linarith
      have h5 := (even_large w hw hσ.le).trans_lt h4
      have hx : 0.01 * halfDist w < c := by
        rcases min_lt_iff.1 h5 with h | h
        · norm_num at h h2; linarith
        · exact h
      have h6 := c1_le hw hσ.le
      have hx2 : halfDist w ≤ η ^ 2 := by norm_num at hx; linarith
      have hx3 : halfDist w ≤ 0.03 := by norm_num at hx h2 ⊢; linarith
      refine fin hx2 (even_bigs ?_) ?_
      · norm_num at h6 h2; linarith
      · by_contra h7
        have h8 : #(bigs w) = 0 := by omega
        have h9 := (isHalf_halves w).2
        have : halves w = 0 := by funext i; exact h9 i (by rw [card_eq_zero.1 h8]; simp)
        rw [this, sub_zero] at near
        norm_num at hx3; linarith
  · change Delta 1 w < c at hΔ
    have h4 := (odd_all w).trans_lt (by simpa [Delta] using hΔ : 1 / 2 - Ex (fun x => sd 1 (lin w x) ^ 2) < c)
    have c1n := c1_nonneg hw
    have hm := c2_mul_le w
    have c2l : ∏ i, cos (2 * π * w i) ≤ 1 := by
      by_contra h5; push Not at h5
      nlinarith [sq_nonneg (halfDist w)]
    have h5 : 1 - ∏ i, cos (2 * π * w i) < 14 * c := by linarith
    have h6 : ∏ i, cos (π * w i) < 2 * c := by linarith
    norm_num at h2
    have hx : halfDist w ≤ 14 * c := by nlinarith [sq_nonneg (halfDist w)]
    refine fin (hx.trans (by linarith)) (even_bigs (by linarith)) ?_
    by_contra h7
    have h8 : bigs w = ∅ := card_eq_zero.1 (by omega)
    have h9 : (∏ i, cos (π * w i)) ^ 2 = ∏ i, (1 - sin (π * w i) ^ 2) := by
      rw [← prod_pow]; exact prod_congr rfl fun i _ => cos_sq' _
    have h10 := one_sub_sum_le (f := fun i => sin (π * w i) ^ 2) (fun i => sq_nonneg _) (fun i => sin_sq_le_one _) univ
    have h11 : ∑ i, sin (π * w i) ^ 2 = halfDist w := sum_congr rfl fun i _ => (min_small (by rw [h8]; simp)).symm
    rw [← h9, h11] at h10
    nlinarith

end Halfspace
