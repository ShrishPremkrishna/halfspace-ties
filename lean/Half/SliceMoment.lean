import Half.SliceCos

/-! # Exponential moments on the slices -/

namespace Halfspace

open Real Filter Topology MeasureTheory Finset

variable {n : ℕ → ℕ}

/-! ### Exponential moments -/

lemma sin_sq_ge (y : ℝ) : 4 / π ^ 2 * dpi y ^ 2 ≤ sin y ^ 2 := by
  have h1 : cos y ^ 2 = cos (dpi y) ^ 2 := by rw [← abs_cos_dpi, sq_abs]
  have h2 := sin_sq_add_cos_sq y
  have h3 := sin_sq_add_cos_sq (dpi y)
  have h4 := pow_le_pow_left₀ (by have := dpi_nonneg y; positivity) (mul_le_sin (dpi_nonneg y) (dpi_le y)) 2
  rw [mul_pow, div_pow] at h4
  linarith

lemma sinh_sq_le {v : ℝ} (h : v ^ 2 ≤ 1) : sinh v ^ 2 ≤ 3 * v ^ 2 := by
  have h1 := cosh_sq v
  have h2 := pow_le_pow_left₀ (cosh_pos v).le (cosh_le_exp_half_sq v) 2
  rw [← exp_natCast_mul, show ((2 : ℕ) : ℝ) * (v ^ 2 / 2) = v ^ 2 by push_cast; ring] at h2
  have h3 := abs_exp_sub_one_le' (v ^ 2)
  rw [abs_of_nonneg (sq_nonneg v)] at h3
  have h4 := (le_abs_self _).trans h3
  have h5 : exp (v ^ 2) ≤ 3 := (exp_le_exp.2 h).trans (by linarith [exp_one_lt_d9])
  nlinarith [sq_nonneg v]

lemma moment_int {n : ℕ} (v k : Fin n → ℝ) (hv : dot v v ≤ 1) (j u : ℝ) :
    Ex (fun x => exp (lin v x) * cos ((lin k x - j) * u)) ≤ exp (3 / 2) * exp (-(2 / π ^ 2) * D k u ^ 2) := by
  set Z : ℂ := (∑ x : Cube n, Complex.exp ((lin v x : ℂ) + Complex.I * (u * lin k x : ℝ))) / 2 ^ n with hZ
  have h1 : ‖Z‖ ^ 2 ≤ ∏ i, (cos (u * k i) ^ 2 + sinh (v i) ^ 2) := norm_Ex_cexp v k u
  have h2 : ∏ i, (cos (u * k i) ^ 2 + sinh (v i) ^ 2) ≤ exp (3 - 4 / π ^ 2 * D k u ^ 2) := by
    have : ∀ i, cos (u * k i) ^ 2 + sinh (v i) ^ 2 ≤ exp (3 * v i ^ 2 - 4 / π ^ 2 * dpi (u * k i) ^ 2) := fun i => by
      have a1 := sin_sq_ge (u * k i)
      have a2 := sin_sq_add_cos_sq (u * k i)
      have a3 := sinh_sq_le ((sq_le_dot v i).trans hv)
      have a4 := add_one_le_exp (3 * v i ^ 2 - 4 / π ^ 2 * dpi (u * k i) ^ 2)
      linarith
    refine (Finset.prod_le_prod₀ (fun i _ => by positivity) fun i _ => this i).trans ?_
    rw [← exp_sum, sum_sub_distrib, ← mul_sum, ← mul_sum, ← D_sq, ← dot_self_eq]
    exact exp_le_exp.2 (by linarith)
  have h3 : ‖Z‖ ≤ exp (3 / 2) * exp (-(2 / π ^ 2) * D k u ^ 2) := by
    refine le_of_sq_le_sq ((h1.trans h2).trans (le_of_eq ?_)) (by positivity)
    rw [← exp_add, ← exp_natCast_mul]; congr 1; push_cast; ring
  have h4 : Ex (fun x => exp (lin v x) * cos ((lin k x - j) * u)) = (Complex.exp (-(Complex.I * (j * u : ℝ))) * Z).re := by
    rw [hZ, mul_div_assoc', mul_sum, Ex]
    have : ((2 : ℂ) ^ n) = ((2 ^ n : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.div_ofReal_re, Complex.re_sum]
    congr 1
    refine sum_congr rfl fun x _ => ?_
    rw [← Complex.exp_add, Complex.exp_re]
    simp only [Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    ring_nf
  rw [h4]
  refine (Complex.re_le_norm _).trans ?_
  rw [norm_mul, show -(Complex.I * (j * u : ℝ)) = ((-(j * u) : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul]
  exact h3

lemma ind_eq_int {n : ℕ} (k : Fin n → ℤ) (j : ℤ) (x : Cube n) :
    (if lin (fun i => (k i : ℝ)) x = j then (1 : ℝ) else 0) = (1 / π) * ∫ u in (0)..π, cos ((lin (fun i => (k i : ℝ)) x - j) * u) := by
  obtain ⟨l, hl⟩ := lin_int k x
  have h2 := int_cos_int ((∑ i, k i) + 2 * l - j)
  have e : (((∑ i, k i) + 2 * l - j : ℤ) : ℝ) = lin (fun i => (k i : ℝ)) x - j := by rw [hl]; push_cast; ring
  rw [e] at h2
  have h3 : (∑ i, k i) + 2 * l - j = 0 ↔ lin (fun i => (k i : ℝ)) x = j := by
    rw [← sub_eq_zero (a := lin (fun i => (k i : ℝ)) x), ← e]; exact_mod_cast Iff.rfl
  rw [h2]; simp only [h3]
  split_ifs <;> simp [pi_ne_zero]

lemma moment_one {n : ℕ} (v : Fin n → ℝ) (k : Fin n → ℤ) (hv : dot v v ≤ 1) (j : ℤ) :
    Ex (fun x => exp (lin v x) * (if lin (fun i => (k i : ℝ)) x = j then 1 else 0))
      ≤ exp (3 / 2) * ∫ u in (0)..π, exp (-(2 / π ^ 2) * D (fun i => (k i : ℝ)) u ^ 2) := by
  simp only [ind_eq_int k j]
  have : Ex (fun x => exp (lin v x) * ((1 / π) * ∫ u in (0)..π, cos ((lin (fun i => (k i : ℝ)) x - j) * u)))
      = (1 / π) * ∫ u in (0)..π, Ex fun x => exp (lin v x) * cos ((lin (fun i => (k i : ℝ)) x - j) * u) := by
    rw [integral_Ex _ fun x => by fun_prop, ← Ex_mul_left]
    refine Ex_congr fun x => ?_
    rw [intervalIntegral.integral_const_mul]; ring
  rw [this]
  have hE := exp_D_cont (fun i => (k i : ℝ)) (2 / π ^ 2)
  have h1 : ∫ u in (0)..π, Ex (fun x => exp (lin v x) * cos ((lin (fun i => (k i : ℝ)) x - j) * u))
      ≤ exp (3 / 2) * ∫ u in (0)..π, exp (-(2 / π ^ 2) * D (fun i => (k i : ℝ)) u ^ 2) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on pi_pos.le (Continuous.intervalIntegrable (by unfold Ex; fun_prop) _ _)
      ((hE.const_mul _).intervalIntegrable _ _) fun u _ => moment_int v _ hv j u
  have h2 : 0 ≤ ∫ u in (0)..π, exp (-(2 / π ^ 2) * D (fun i => (k i : ℝ)) u ^ 2) :=
    intervalIntegral.integral_nonneg pi_pos.le fun u _ => (exp_pos _).le
  have h3 : 1 / π ≤ 1 := by rw [div_le_one pi_pos]; linarith [pi_gt_three]
  calc _ ≤ (1 / π) * (exp (3 / 2) * ∫ u in (0)..π, exp (-(2 / π ^ 2) * D (fun i => (k i : ℝ)) u ^ 2)) := by gcongr
    _ ≤ 1 * _ := by gcongr
    _ = _ := one_mul _

/-- The constant depends only on the bound `B`. -/
theorem Lat.slice_moment (B : ℝ) : ∃ C, ∀ (n : ℕ → ℕ) (L : Lat n), L.B ≤ B → ∀ᶠ m in atTop, ∀ (v : Fin (n m) → ℝ) (j : ℤ),
    dot v v ≤ 1 → √(L.N m) * Ex (fun x => exp |lin v x| * (if lin (L.kr m) x = j then 1 else 0)) ≤ C := by
  refine ⟨2 * (exp (3 / 2) * √(π * B / (2 / π ^ 2))), fun n L hB => ?_⟩
  filter_upwards [L.period_le (c := 2 / π ^ 2) (by positivity)] with m h v j hv
  have h1 := moment_one v (L.k m) hv j
  have h2 := moment_one (-v) (L.k m) (by simpa [dot] using hv) j
  have h3 : Ex (fun x => exp |lin v x| * (if lin (L.kr m) x = j then 1 else 0))
      ≤ 2 * (exp (3 / 2) * ∫ u in (0)..π, exp (-(2 / π ^ 2) * D (L.kr m) u ^ 2)) := by
    refine le_trans ?_ ((add_le_add h1 h2).trans (le_of_eq (two_mul _).symm))
    rw [← Ex_add]
    refine Ex_mono fun x => ?_
    have e : lin (-v) x = -lin v x := by simp [lin]
    rw [← add_mul, e]
    change _ ≤ (exp (lin v x) + exp (-lin v x)) * (if lin (L.kr m) x = j then 1 else 0)
    refine mul_le_mul_of_nonneg_right ?_ (by split_ifs <;> norm_num)
    rcases abs_choice (lin v x) with h | h <;> rw [h] <;> linarith [exp_pos (lin v x), exp_pos (-lin v x)]
  calc _ ≤ √(L.N m) * (2 * (exp (3 / 2) * ∫ u in (0)..π, exp (-(2 / π ^ 2) * D (L.kr m) u ^ 2))) := by gcongr
    _ = 2 * (exp (3 / 2) * (√(L.N m) * ∫ u in (0)..π, exp (-(2 / π ^ 2) * D (L.kr m) u ^ 2))) := by ring
    _ ≤ 2 * (exp (3 / 2) * √(π * L.B / (2 / π ^ 2))) := by gcongr
    _ ≤ _ := by gcongr

end Halfspace
