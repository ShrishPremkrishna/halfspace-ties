import Half.RWeight

/-! # Mean signs and radial coefficients from shifted absolute moments -/

namespace Halfspace.R
open Real Finset
noncomputable section

lemma deriv_diff {a b : ℝ} (h : a < b) : Q1 b - Q1 a ≤ b - a := by
  obtain ⟨x, -, hx⟩ := exists_hasDerivAt_eq_slope Q1 (fun s => k0 * exp (-s ^ 2 / 2)) h
    (fun s _ => (Q1_deriv s).continuousAt.continuousWithinAt) (fun s _ => Q1_deriv s)
  have hk : k0 ≤ 1 := by
    have h1 : 2 / π ≤ 1 := by rw [div_le_one pi_pos]; linarith [pi_gt_three]
    nlinarith [k0_sq]
  have he : exp (-x ^ 2 / 2) ≤ 1 := by rw [exp_le_one_iff]; nlinarith [sq_nonneg x]
  have hu := (mul_le_of_le_one_left (exp_pos _).le hk).trans he
  rw [hx, div_le_one (sub_pos.mpr h)] at hu
  exact hu

lemma moment_bounds {a b : ℝ} (h : a < b) :
    (Q1 b - (b-a)) * (b-a) ≤ Q b - Q a ∧ Q b - Q a ≤ (Q1 a + (b-a)) * (b-a) := by
  obtain ⟨x, ⟨hx, hy⟩, he⟩ := exists_hasDerivAt_eq_slope Q Q1 h
    (fun s _ => (Q_deriv s).continuousAt.continuousWithinAt) (fun s _ => Q_deriv s)
  rw [← (eq_div_iff (sub_pos.mpr h).ne').mp he]
  exact ⟨mul_le_mul_of_nonneg_right (by linarith [deriv_diff hy]) (sub_pos.mpr h).le,
    mul_le_mul_of_nonneg_right (by linarith [deriv_diff hx]) (sub_pos.mpr h).le⟩

variable {n m : ℕ} {r : ℝ}

structure Regular (a : Fin n → ℝ) (r : ℝ) : Prop where
  unit : dot a a = 1
  bound : ∀ i, |a i| ≤ 1 / r ^ 4

variable {a : Fin n → ℝ} {b : Fin m → ℝ}

lemma moment (hr : 1 ≤ r) (ha : Regular a r) (s : ℝ) :
    |Ex (fun x => |lin a x + s|) - Q s| ≤ 3 * (1 / r ^ 2) ^ 2 := by
  rw [div_pow, one_pow, ← pow_mul]
  exact mean_shift a ((dot_self_eq _).symm.trans ha.unit) ha.bound
    (div_le_self (by norm_num) (one_le_pow₀ hr)) s

lemma subgradient (hr : 1 ≤ r) (ha : Regular a r) (s : ℝ) (f : Cube n → ℝ)
    (hf : ∀ x, |f x| ≤ 1) (he : ∀ x, f x * (lin a x + s) = |lin a x + s|) :
    |Ex f - Q1 s| ≤ 7 / r ^ 2 := by
  have hr0 : 0 < r := by linarith
  let t := 1 / r ^ 2
  have ht : 0 < t := by unfold t; positivity
  have hs (u : ℝ) : Q s + Ex f * (u - s) ≤ Q u + 6 * t ^ 2 := by
    have h := Ex_mono fun x => show |lin a x + s| + f x * (u - s) ≤ |lin a x + u| by
      rw [← he x, ← mul_add, add_assoc, add_sub_cancel]
      exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (hf _))
    rw [Ex_add, Ex_mul_right] at h
    unfold t
    linarith [(abs_le.mp (moment hr ha s)).1, (abs_le.mp (moment hr ha u)).2]
  rw [show 7 / r ^ 2 = 7 * t by unfold t; ring, abs_le]
  constructor
  · apply le_of_mul_le_mul_right _ ht
    linarith [(moment_bounds (show s - t < s by linarith)).1, hs (s - t)]
  · apply le_of_mul_le_mul_right _ ht
    linarith [(moment_bounds (show s < s + t by linarith)).2, hs (s + t)]

def resp (a : Fin n → ℝ) (s : ℝ) (y : Cube n) := Real.sign (lin a y + s)
def rad (a : Fin n → ℝ) (s : ℝ) := Ex fun y => resp a s y * lin a y

lemma mean_bound (hr : 1 ≤ r) (ha : Regular a r) (s : ℝ) :
    |Ex (resp a s) - Q1 s| ≤ 7 / r ^ 2 :=
  subgradient hr ha s _ (fun _ => abs_sign_le _) (fun _ => sign_mul_abs' _)

lemma tie_bound (hr : 1 ≤ r) (ha : Regular a r) (s : ℝ) :
    Ex (fun y => if lin a y + s = 0 then 1 else (0:ℝ)) ≤ 14 / r ^ 2 := by
  have h := subgradient hr ha s (fun y => resp a s y + if lin a y + s = 0 then 1 else 0)
    (fun y => by unfold resp; split_ifs with hy; · simp [hy]
                 simpa using abs_sign_le (lin a y + s))
    (fun y => by unfold resp; split_ifs with hy; · simp [hy]
                 simpa using sign_mul_abs' (lin a y + s))
  rw [Ex_add] at h
  linarith [(abs_le.mp h).2, (abs_le.mp (mean_bound hr ha s)).1,
    show 14 / r ^ 2 = 2 * (7 / r ^ 2) by ring]

lemma mean_diff (hr : 1 ≤ r) (ha : Regular a r) (hb : Regular b r) (s : ℝ) :
    |Ex (resp a s) - Ex (resp b s)| ≤ 14 / r ^ 2 := by
  rw [show 14 / r ^ 2 = 7 / r ^ 2 + 7 / r ^ 2 by ring]
  exact (abs_sub_le _ (Q1 s) _).trans (add_le_add (mean_bound hr ha s)
    (by rw [abs_sub_comm]; exact mean_bound hr hb s))

lemma rad_eq (a : Fin n → ℝ) (s : ℝ) :
    rad a s = Ex (fun y => |lin a y + s|) - s * Ex (resp a s) := by
  rw [rad, ← Ex_mul_left, ← Ex_sub]
  refine Ex_congr fun y => ?_
  unfold resp
  rw [← sign_mul_abs' (lin a y + s)]
  ring

lemma rad_far (hr : 1 ≤ r) (ha : Regular a r) {s : ℝ} (hs : r ≤ |s|) :
    |rad a s| ≤ 2 / r := by
  have hr0 : 0 < r := by linarith
  have h0 : Ex (lin a) = 0 := by
    have h := Ex_equiv neg (lin a)
    simp only [lin_neg, Ex_neg] at h
    linarith
  have h1 (y : Cube n) :
      |(resp a s y - Real.sign s) * lin a y| ≤ 2 * lin a y ^ 2 / r := by
    rw [le_div_iff₀ hr0, abs_mul]
    by_cases hy : |lin a y| < r
    · have he : resp a s y = Real.sign s := by
        unfold resp
        rcases lt_or_ge s 0 with h | h
        · rw [abs_of_neg h] at hs
          rw [Real.sign_of_neg (by linarith [le_abs_self (lin a y)] : lin a y + s < 0), Real.sign_of_neg h]
        · rw [abs_of_nonneg h] at hs
          rw [Real.sign_of_pos (by linarith [neg_le_abs (lin a y)] : 0 < lin a y + s),
            Real.sign_of_pos (by linarith : 0 < s)]
      rw [he, sub_self, abs_zero, zero_mul, zero_mul]
      positivity
    calc _ ≤ 2 * |lin a y| * |lin a y| := by
            gcongr
            · exact (abs_sub _ _).trans (by linarith [show |resp a s y| ≤ 1 from abs_sign_le _, abs_sign_le s])
            · exact le_of_not_gt hy
      _ = _ := by rw [mul_assoc, ← sq, sq_abs]
  have h := (abs_Ex_le _).trans (Ex_mono h1)
  simp only [sub_mul, Ex_sub, Ex_mul_left, h0, mul_zero, sub_zero, Ex_div, Ex_sq, ha.unit, mul_one] at h
  exact h

lemma rad_diff (hr : 1 ≤ r) (ha : Regular a r) (hb : Regular b r) (s : ℝ) :
    |rad a s - rad b s| ≤ 20 / r := by
  have hr0 : 0 < r := by linarith
  rcases le_total r |s| with hs | hs
  · exact (abs_sub _ _).trans (by linarith [rad_far hr ha hs, rad_far hr hb hs,
      show 20 / r = 10 * (2 / r) by ring, show 0 ≤ 2 / r by positivity])
  have h := mul_le_mul hs (mean_diff hr ha hb s) (abs_nonneg _) hr0.le
  rw [← abs_mul, mul_sub, show r * (14 / r ^ 2) = 14 / r by field_simp] at h
  have hu : (1 / r ^ 2) ^ 2 ≤ 1 / r := by
    rw [div_pow, one_pow, ← pow_mul]; gcongr; exact le_self_pow₀ hr (by decide)
  rw [rad_eq, rad_eq, abs_le]
  constructor <;> linarith [(abs_le.mp h).1, (abs_le.mp h).2, (abs_le.mp (moment hr ha s)).1,
    (abs_le.mp (moment hr ha s)).2, (abs_le.mp (moment hr hb s)).1, (abs_le.mp (moment hr hb s)).2,
    show 20 / r = 14 / r + 6 * (1 / r) by ring]

end
end Halfspace.R
