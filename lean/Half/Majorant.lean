import Half.Dist

/-! # The trigonometric majorant, and the convex function `H` -/

namespace Halfspace

open Real Finset

/-- The difference of the two sides of `majorant` at `z = y / π`, and its derivatives. -/
theorem maj_hasDerivAt (y : ℝ) : HasDerivAt (fun y => 3 / 7 - cos y / 2 + cos (2 * y) / 14 - y ^ 2 / π ^ 2)
    (sin y / 2 - sin (2 * y) / 7 - 2 * y / π ^ 2) y := by
  have h1 : HasDerivAt (fun y : ℝ => cos (2 * y)) (-sin (2 * y) * 2) y := by
    simpa using ((hasDerivAt_id y).const_mul 2).cos
  refine ((((hasDerivAt_const y (3 / 7 : ℝ)).sub ((hasDerivAt_cos y).div_const 2)).add (h1.div_const 14)).sub
    ((hasDerivAt_pow 2 y).div_const (π ^ 2))).congr_deriv ?_
  push_cast; ring

theorem maj_hasDerivAt2 (y : ℝ) : HasDerivAt (fun y => sin y / 2 - sin (2 * y) / 7 - 2 * y / π ^ 2)
    (cos y / 2 - 2 / 7 * (2 * cos y ^ 2 - 1) - 2 / π ^ 2) y := by
  have h1 : HasDerivAt (fun y : ℝ => sin (2 * y)) (cos (2 * y) * 2) y := by
    simpa using ((hasDerivAt_id y).const_mul 2).sin
  refine ((((hasDerivAt_sin y).div_const 2).sub (h1.div_const 7)).sub (((hasDerivAt_id y).const_mul 2).div_const (π ^ 2))).congr_deriv ?_
  rw [cos_two_mul]; ring

theorem maj_nonneg {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ π) : 0 ≤ 3 / 7 - cos y / 2 + cos (2 * y) / 14 - y ^ 2 / π ^ 2 := by
  set F : ℝ → ℝ := fun y => 3 / 7 - cos y / 2 + cos (2 * y) / 14 - y ^ 2 / π ^ 2 with hF
  set F1 : ℝ → ℝ := fun y => sin y / 2 - sin (2 * y) / 7 - 2 * y / π ^ 2 with hF1
  have hp := pi_pos
  have hπ : 2 / π ^ 2 < 3 / 14 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith [pi_gt_d2]
  have hπ0 : 0 < 2 / π ^ 2 := by positivity
  -- the sign change of the second derivative, as a function of the cosine
  obtain ⟨c0, ⟨c1, c2⟩, hc⟩ : ∃ c ∈ Set.Icc (-1 : ℝ) 1, c / 2 - 2 / 7 * (2 * c ^ 2 - 1) - 2 / π ^ 2 = 0 := by
    have hcont : ContinuousOn (fun c : ℝ => c / 2 - 2 / 7 * (2 * c ^ 2 - 1) - 2 / π ^ 2) (Set.Icc (-1) 1) := by fun_prop
    exact intermediate_value_Icc (by norm_num) hcont ⟨by norm_num; linarith, by norm_num; linarith⟩
  have hbr : 0 < 1 / 2 - 4 / 7 * (1 + c0) := by
    by_contra h
    nlinarith
  set y0 := arccos c0 with hy0
  have y1 : 0 ≤ y0 := arccos_nonneg _
  have y2 : y0 ≤ π := arccos_le_pi _
  have ycos : cos y0 = c0 := cos_arccos c1 c2
  have key : ∀ y, cos y / 2 - 2 / 7 * (2 * cos y ^ 2 - 1) - 2 / π ^ 2 = (cos y - c0) * (1 / 2 - 4 / 7 * (cos y + c0)) := fun y => by
    linear_combination hc
  have br : ∀ y, 0 ≤ 1 / 2 - 4 / 7 * (cos y + c0) := fun y => by linarith [cos_le_one y]
  have F0 : F 0 = 0 := by simp [hF]; norm_num
  have Fπ : F π = 0 := by simp only [hF, cos_pi, cos_two_pi]; field_simp; norm_num
  have F10 : F1 0 = 0 := by simp [hF1]
  -- on `[0, y0]` the function increases
  have m1 : MonotoneOn F1 (Set.Icc 0 y0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) (fun y _ => (maj_hasDerivAt2 y).continuousAt.continuousWithinAt)
      (fun y _ => (maj_hasDerivAt2 y).differentiableAt.differentiableWithinAt) fun y hy => ?_
    rw [(maj_hasDerivAt2 y).deriv, key]
    have hy' := interior_subset hy
    have : c0 ≤ cos y := by rw [← ycos]; exact cos_le_cos_of_nonneg_of_le_pi hy'.1 y2 hy'.2
    exact mul_nonneg (by linarith) (br y)
  have m2 : MonotoneOn F (Set.Icc 0 y0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) (fun y _ => (maj_hasDerivAt y).continuousAt.continuousWithinAt)
      (fun y _ => (maj_hasDerivAt y).differentiableAt.differentiableWithinAt) fun y hy => ?_
    rw [(maj_hasDerivAt y).deriv]
    have hy' := interior_subset hy
    have := m1 (Set.left_mem_Icc.2 y1) hy' hy'.1
    rw [F10] at this; exact this
  have Fy0 : 0 ≤ F y0 := by have := m2 (Set.left_mem_Icc.2 y1) (Set.right_mem_Icc.2 y1) y1; rwa [F0] at this
  by_cases h : y ≤ y0
  · have := m2 (Set.left_mem_Icc.2 y1) ⟨h0, h⟩ h0; rwa [F0] at this
  push Not at h
  -- on `[y0, π]` it is concave
  have dF : deriv F = F1 := funext fun y => (maj_hasDerivAt y).deriv
  have cc : ConcaveOn ℝ (Set.Icc y0 π) F := by
    refine concaveOn_of_deriv2_nonpos' (convex_Icc _ _) (fun y _ => (maj_hasDerivAt y).differentiableAt.differentiableWithinAt)
      (fun y _ => by rw [dF]; exact (maj_hasDerivAt2 y).differentiableAt.differentiableWithinAt) fun y hy => ?_
    rw [Function.iterate_succ, Function.iterate_one, Function.comp_apply, dF, (maj_hasDerivAt2 y).deriv, key]
    have : cos y ≤ c0 := by rw [← ycos]; exact cos_le_cos_of_nonneg_of_le_pi y1 hy.2 hy.1
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (br y)
  have := cc.min_le_of_mem_Icc (Set.left_mem_Icc.2 y2) (Set.right_mem_Icc.2 y2) ⟨h.le, h1⟩
  rw [Fπ, min_eq_right Fy0] at this; exact this

theorem majorant (z : ℝ) (hz : |z| ≤ 1) : z ^ 2 ≤ (1 - cos (π * z)) / 2 - sin (π * z) ^ 2 / 7 := by
  have h := maj_nonneg (y := π * |z|) (by positivity) (by nlinarith [pi_pos])
  have e : cos (π * |z|) = cos (π * z) := by rw [← abs_of_pos pi_pos, ← abs_mul, cos_abs, abs_of_pos pi_pos]
  rw [cos_two_mul, e, mul_pow, sq_abs, mul_div_cancel_left₀ _ (by positivity)] at h
  rw [sin_sq]; linarith

/-! ## The distances to odd and to even integers -/

theorem sd0_le (y : ℝ) (z : ℤ) : sd 0 y ≤ |y - (2 * z + 1)| := by
  simp only [sd, ite_true]
  have h1 := Int.floor_le (y / 2)
  have h2 := Int.lt_floor_add_one (y / 2)
  set f := ⌊y / 2⌋
  have h3 : |y - (2 * (f : ℝ) + 1)| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
  rcases lt_trichotomy z f with h | h | h
  · have : (z : ℝ) + 1 ≤ f := by exact_mod_cast h
    exact h3.trans ((by linarith : (1 : ℝ) ≤ y - (2 * z + 1)).trans (le_abs_self _))
  · rw [h]
  · have : (f : ℝ) + 1 ≤ z := by exact_mod_cast h
    refine h3.trans ((by linarith : (1 : ℝ) ≤ -(y - (2 * z + 1))).trans (neg_le_abs _))

theorem sd1_le (y : ℝ) (z : ℤ) : sd 1 y ≤ |y - 2 * z| := by
  simp only [sd, one_ne_zero, ite_false]
  have h := round_le (y / 2) z
  have e : ∀ w : ℝ, |y - 2 * w| = 2 * |y / 2 - w| := fun w => by
    rw [← abs_two, ← abs_mul, abs_two]; congr 1; ring
  rw [e, e]; linarith

theorem sd_nonneg (p : Fin 2) (y : ℝ) : 0 ≤ sd p y := by unfold sd; split_ifs <;> exact abs_nonneg _

theorem sd_le_one (p : Fin 2) (y : ℝ) : sd p y ≤ 1 := by
  unfold sd; split_ifs
  · have h1 := Int.floor_le (y / 2)
    have h2 := Int.lt_floor_add_one (y / 2)
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · have h := abs_sub_round (y / 2)
    obtain ⟨h1, h2⟩ := abs_le.1 h
    exact abs_le.2 ⟨by linarith, by linarith⟩

theorem sd_neg (p : Fin 2) (y : ℝ) : sd p (-y) = sd p y := by
  have h : ∀ y, sd p (-y) ≤ sd p y := fun y => by
    fin_cases p
    · refine (sd0_le (-y) (-⌊y / 2⌋ - 1)).trans (le_of_eq ?_)
      simp only [sd, Fin.zero_eta, ite_true]
      rw [← abs_neg]; congr 1; push_cast; ring
    · refine (sd1_le (-y) (-round (y / 2))).trans (le_of_eq ?_)
      simp only [sd, Fin.mk_one, one_ne_zero, ite_false]
      rw [← abs_neg]; congr 1; push_cast; ring
  exact le_antisymm (h y) (by simpa using h (-y))

theorem H_neg (p : Fin 2) (y : ℝ) : H p (-y) = H p y := by simp only [H, sd_neg, neg_sq]

theorem H_abs (p : Fin 2) (y : ℝ) : H p |y| = H p y := by
  rcases abs_choice y with h | h <;> rw [h]
  exact H_neg p y

theorem H_zero_eq (y : ℝ) : H 0 y = (y ^ 2 + 1 - sd 0 y ^ 2) / 2 := by simp [H]

theorem H_one_eq (y : ℝ) : H 1 y = (y ^ 2 - sd 1 y ^ 2) / 2 := by simp [H]

theorem H_ge_abs (y : ℝ) : |y| ≤ H 0 y := by
  rw [← H_abs, H_zero_eq]
  have h := sd0_le |y| 0
  have h2 := pow_le_pow_left₀ (sd_nonneg _ _) h 2
  rw [sq_abs] at h2; push_cast at h2
  nlinarith

theorem H_le (y : ℝ) : H 0 y ≤ |y| + y ^ 2 := by
  rw [← H_abs, H_zero_eq, ← sq_abs y]
  have y0 := abs_nonneg y
  by_cases h : 1 ≤ |y|
  · nlinarith [sq_nonneg (sd 0 |y|)]
  · push Not at h
    have h1 : 1 - |y| ≤ sd 0 |y| := by
      simp only [sd, ite_true]
      have : ⌊|y| / 2⌋ = 0 := Int.floor_eq_zero_iff.2 ⟨by positivity, by linarith⟩
      rw [this]; push_cast; rw [abs_sub_comm]; refine le_trans (by linarith) (le_abs_self _)
    have h2 := pow_le_pow_left₀ (by linarith) h1 2
    nlinarith

/-- A partial sum over even or odd numbers, without the positive parts. -/
theorem sum_part (p : Fin 2) (a : ℝ) (l r : ℕ) (hr : 2 * r ≤ l + (p : ℕ)) :
    ∑ i ∈ Icc 1 r, 2 * (a - (2 * (i : ℝ) - ((p : ℕ) : ℝ))) ≤ ∑ j ∈ (Icc 1 l).filter (fun j => j % 2 = (p : ℕ)), 2 * max (a - j) 0 := by
  have hp : (p : ℕ) < 2 := p.2
  have hinj : Set.InjOn (fun i : ℕ => 2 * i - (p : ℕ)) (Icc 1 r) := fun i hi j hj h => by
    simp only [coe_Icc, Set.mem_Icc] at hi hj h; omega
  have hsub : (Icc 1 r).image (fun i : ℕ => 2 * i - (p : ℕ)) ⊆ (Icc 1 l).filter (fun j => j % 2 = (p : ℕ)) := fun j hj => by
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hj
    simp only [mem_Icc, mem_filter] at hi ⊢; omega
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub fun j _ _ => by positivity)
  rw [sum_image hinj]
  refine sum_le_sum fun i hi => ?_
  have h1 : (p : ℕ) ≤ 2 * i := by have := (mem_Icc.1 hi).1; omega
  rw [Nat.cast_sub h1]; push_cast
  linarith [le_max_left (a - (2 * (i : ℝ) - ((p : ℕ) : ℝ))) 0]

theorem sum_part_eq (a q : ℝ) (r : ℕ) : ∑ i ∈ Icc 1 r, 2 * (a - (2 * (i : ℝ) - q)) = 2 * r * a - 2 * r * (r + 1) + 2 * r * q := by
  induction r with
  | zero => simp
  | succ r ih => rw [sum_Icc_succ_top (by omega), ih]; push_cast; ring

/-- The sum that defines `H`, cut off at `l`. -/
theorem H_trunc (p : Fin 2) (y : ℝ) (l : ℕ) : H p y ≤ (if p = 0 then |y| else 0)
    + ∑ j ∈ (Icc 1 l).filter (fun j => j % 2 = (p : ℕ)), 2 * max (|y| - j) 0 + (if (l : ℝ) < |y| then y ^ 2 else 0) := by
  have s0 : 0 ≤ ∑ j ∈ (Icc 1 l).filter (fun j => j % 2 = (p : ℕ)), 2 * max (|y| - j) 0 := sum_nonneg fun j _ => by positivity
  have y0 := abs_nonneg y
  split_ifs with hp hl hl
  · subst hp; linarith [H_le y]
  · subst hp
    push Not at hl
    set r := ⌊|y| / 2⌋₊ with hr
    have r1 : (r : ℝ) ≤ |y| / 2 := Nat.floor_le (by positivity)
    have r2 : 2 * r ≤ l + ((0 : Fin 2) : ℕ) := by
      have : (2 * r : ℝ) ≤ l := by linarith
      simp only [Fin.val_zero, add_zero]; exact_mod_cast this
    have h1 := sum_part 0 |y| l r r2
    rw [sum_part_eq] at h1
    have h2 : sd 0 |y| = |(|y| - (2 * r + 1))| := by
      simp only [sd, ite_true]
      rw [show ⌊|y| / 2⌋ = (r : ℤ) from (Int.natCast_floor_eq_floor (by positivity)).symm]; norm_cast
    rw [← H_abs, H_zero_eq, h2, sq_abs (|y| - (2 * r + 1))]
    simp only [Fin.val_zero, Nat.cast_zero, mul_zero, add_zero] at h1 ⊢
    nlinarith
  · have : p = 1 := by omega
    subst this
    rw [H_one_eq]; nlinarith [sq_nonneg (sd 1 y), sq_nonneg y]
  · have : p = 1 := by omega
    subst this
    push Not at hl
    have hn : 0 ≤ round (|y| / 2) := by
      by_contra h
      push Not at h
      have h1 : (round (|y| / 2) : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h
      have := (abs_le.1 (abs_sub_round (|y| / 2))).2
      linarith
    obtain ⟨r, hr⟩ := Int.eq_ofNat_of_zero_le hn
    have hr' : (round (|y| / 2) : ℝ) = r := by rw [hr]; norm_cast
    have r2 : 2 * r ≤ l + ((1 : Fin 2) : ℕ) := by
      have h1 := (abs_le.1 (abs_sub_round (|y| / 2))).1
      rw [hr'] at h1
      have : (2 * r : ℝ) ≤ l + 1 := by linarith
      simp only [Fin.val_one]; exact_mod_cast this
    have h1 := sum_part 1 |y| l r r2
    rw [sum_part_eq] at h1
    have h2 : sd 1 |y| = |(|y| - 2 * r)| := by simp only [sd, one_ne_zero, ite_false]; rw [hr']
    rw [← H_abs, H_one_eq, h2, sq_abs (|y| - 2 * r)]
    simp only [Fin.val_one, Nat.cast_one, mul_one] at h1 ⊢
    nlinarith

end Halfspace
