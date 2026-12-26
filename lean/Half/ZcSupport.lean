import Half.ZcJump

/-! # A support test with a variable radius, including the ties -/

namespace Halfspace.Z
open Real Finset X
noncomputable section
variable {n : ℕ} {k : Fin n → ℤ} {p : Fin 2} {d t R : ℝ} {b v : Fin n → ℝ}

lemma support_scalar {c l y s : ℝ} (hs : 0 < s) (hr : 0 < R) (hb : s ≤ R * t)
    (hal : Aligned c l t) (hf : l + s * y ≠ 0) :
    |c| + R * (Real.sign c * y + |y| * (if c = 0 then 1 else 0)) ≤
      Real.sign (l + s * y) * (c + R * y) := by
  rcases lt_trichotomy c 0 with h | h | h
  · rw [abs_of_neg h, Real.sign_of_neg h, ite_eq_right h.ne]
    rcases lt_or_gt_of_ne hf with h1 | h1
    · rw [Real.sign_of_neg h1]; linarith
    rw [Real.sign_of_pos h1]
    have h2 := hal.2.2 h
    have h3 : 0 < t := pos_of_mul_pos_right (hs.trans_le hb) hr.le
    apply le_of_mul_le_mul_left _ hs
    nlinarith [mul_le_mul_of_nonpos_right hb h.le]
  · rw [hal.1 h, zero_add, sign_smul hs, h]
    simp only [abs_zero, Real.sign_zero, zero_mul, zero_add, ite_true, mul_one]
    rw [mul_left_comm, sign_mul_abs']
  · rw [abs_of_pos h, Real.sign_of_pos h, ite_eq_right h.ne']
    rcases lt_or_gt_of_ne hf with h1 | h1
    · rw [Real.sign_of_neg h1]
      have h2 := hal.2.1 h
      have h3 : 0 < t := pos_of_mul_pos_right (hs.trans_le hb) hr.le
      apply le_of_mul_le_mul_left _ hs
      nlinarith [mul_le_mul_of_nonneg_right hb h.le]
    rw [Real.sign_of_pos h1]; linarith

lemma scale_weight (hp : 0 < N k) (a : Fin n → ℝ) :
    W a / P k ^ 2 = N k * (W a / k0 ^ 2) := by
  have hk := k0_pos
  rw [P, z, mul_pow, div_pow, sq_sqrt hp.le]
  field_simp


def moment (k : Fin n → ℤ) (c : Fin n → ℝ) := Ex (fun x => |lin c x|) / P k
def signed (k : Fin n → ℤ) (c v : Fin n → ℝ) :=
  Ex (fun x => Real.sign (lin c x) * lin v x) / P k
def massAbs (k : Fin n → ℤ) (c v : Fin n → ℝ) :=
  Ex (fun x => |lin v x| * (if lin c x = 0 then 1 else 0)) / P k

lemma support_test (hn : 0 < N k) {a c : Fin n → ℝ} {l : Cube n → ℝ} {s : ℝ}
    (hv : dot v v = 1) (ho : dot c v = 0) (hs : 0 < s) (hr : 0 < R) (hb : s ≤ R*t)
    (hal : ∀ x, Aligned (lin c x) (l x) t) (hf : ∀ x, lin a x ≠ 0)
    (he : ∀ x, lin a x = l x + s * lin v x) :
    2 * (moment k c + R * (signed k c v + massAbs k c v)) - dot c c - R^2 - N k ≤
      N k * (W a / k0^2 - 1) := by
  have hpt (x : Cube n) : |lin c x| + R * (Real.sign (lin c x) * lin v x +
      |lin v x| * (if lin c x = 0 then 1 else 0)) ≤ Real.sign (lin a x) * lin (c + R • v) x := by
    rw [he, lin_add c (R • v), lin_smul]
    exact support_scalar hs hr hb (hal x) ((he x) ▸ hf x)
  have hp := Ppos hn
  have hh := div_le_div_of_nonneg_right (Ex_mono hpt) hp.le
  rw [Ex_add, Ex_mul_left, Ex_add, add_div, mul_div_assoc, add_div] at hh
  have hw := weight_test a (c + R • v) hp
  rw [scale_weight hn, dot_add_self, dot_smul_right, ho, dot_smul_left, dot_smul_right, hv] at hw
  unfold signed massAbs moment
  linarith only [hh,hw]

lemma dot_kr (k : Fin n → ℤ) : dot (kr k) (kr k) = N k := dot_self_eq _

lemma massAbs_kr (k : Fin n → ℤ) (v : Fin n → ℝ) :
    massAbs k (kr k) v = E k 0 (fun x => |lin v x|) := by simp [massAbs, E, level]

lemma normalize_perturbation (h : b ≠ 0) (ho : dot (kr k) b = 0) :
    ∃ r : ℝ, ∃ v : Fin n → ℝ, 0 < r ∧ r = √(dot b b) ∧
      dot v v = 1 ∧ dot (kr k) v = 0 ∧ b = r • v := by
  refine ⟨_,hat b,hat_pos h,rfl,hat_self h,?_,?_⟩
  · rw [hat,dot_smul_right,ho,mul_zero]
  · rw [hat,smul_smul,mul_inv_cancel₀ (hat_pos h).ne',one_smul]

lemma radial_test (hn : 0 < N k) (hv : dot v v = 1) (ho : dot (kr k) v = 0)
    {r : ℝ} (hr : 0 < r) (hb : r ≤ R) (hf : ∀ x, lin (kr k + r • v) x ≠ 0) :
    2 * (moment k (kr k) - N k) +
      2 * R * (signed k (kr k) v + E k 0 (fun x => |lin v x|)) - R^2 ≤
      N k * (W (kr k + r • v) / k0^2 - 1) := by
  have ht := support_test hn hv ho hr (hr.trans_le hb) (t := 1) (by simpa)
    (l := lin (kr k)) (fun x => by simp [Aligned]) hf (fun x => by rw [lin_add, lin_smul])
  rw [dot_kr, massAbs_kr] at ht
  linarith only [ht]

lemma nonzero_of_mass (hm : 0 < E k 0 (fun _ => 1)) (hf : ∀ x, lin (kr k + b) x ≠ 0) :
    b ≠ 0 := by
  rintro rfl
  simp only [add_zero] at hf
  simp [E,level,hf] at hm

lemma Base.theta_lower (h : Base k p d) : 1 ≤ theta k := by
  rw [theta, le_div_iff₀ h.pos, one_mul]
  exact sum_le_sum fun i _ => sub_nonneg.mp (int_gap h.nn i).2

def corrCost (H T : ℝ) := 0.36 * H * T + 0.0002

lemma Base.corr_le (h : Base k p d) : corrCost d √(theta k) ≤ 0.044 := by
  have ht : √(theta k) ≤ 3.47 := sqrt_le_iff.mpr ⟨by norm_num,by linarith [h.fourth]⟩
  unfold corrCost
  linarith [mul_le_mul h.d_le ht (sqrt_nonneg _) (by norm_num)]

lemma Facts.signed_ge (f : Facts k p d) (hv : dot v v = 1) (ho : dot (kr k) v = 0) :
    -corrCost d √(theta k) ≤ signed k (kr k) v := (abs_le.mp (f.corr v hv ho)).1

lemma even_late (h : Base k 0 d) (f : Facts k 0 d) (ht : 3.1 ≤ theta k) : Win k 0.411 := by
  intro b ho hb hf
  have hn := nonzero_of_mass (lt_of_lt_of_le (by norm_num) (f.mass rfl)) hf
  obtain ⟨r,v,hr,he,hv,hk,eq⟩ := normalize_perturbation hn ho
  rw [← he] at hb
  rw [eq] at hf ⊢
  have hc : N k + theta k / 12 - 1/3 - 0.0001 ≤ moment k (kr k) := f.first
  linarith only [radial_test h.pos hv hk hr hb hf,hc,f.signed_ge hv hk,
    f.tie rfl v hv hk,h.corr_le,ht]

lemma doubled (h : Double k d) (f : DoubleFacts k) : Win k 0.581 := by
  intro b ho hb hf
  have hn := nonzero_of_mass (lt_of_lt_of_le (by norm_num) f.mass) hf
  obtain ⟨r,v,hr,he,hv,hk,eq⟩ := normalize_perturbation hn ho
  rw [← he] at hb
  rw [eq] at hf ⊢
  have hc : N k - 0.002 ≤ moment k (kr k) := f.first
  have hs : -0.040 ≤ signed k (kr k) v := (abs_le.mp (f.corr v hv hk)).1
  linarith only [radial_test h.pos hv hk hr hb hf,hc,hs,f.tie v hv hk]

lemma odd_inner (h : Inner k 1 d) (f : Facts k 1 d) : Win k 0.301 := by
  intro b ho hb hf
  have hc : N k + theta k / 12 - -(1/6) - 0.0001 ≤ moment k (kr k) := f.first
  by_cases hn : b = 0
  · rw [hn, add_zero]
    have hw := weight_test (kr k) (kr k) (Ppos h.pos)
    rw [scale_weight h.pos,dot_kr] at hw
    simp only [sign_mul_abs'] at hw
    unfold moment at hc
    linarith only [hw,hc,h.toBase.theta_lower]
  obtain ⟨r,v,hr,he,hv,hk,eq⟩ := normalize_perturbation hn ho
  rw [← he] at hb
  rw [eq] at hf ⊢
  have hz : 0 ≤ E k 0 (fun x => |lin v x|) :=
    div_nonneg (Ex_nonneg fun x => mul_nonneg (abs_nonneg _) (level_nn _ _ _)) (Ppos h.pos).le
  linarith only [radial_test h.pos hv hk hr hb hf,hc,hz,h.toBase.theta_lower,
    h.toBase.corr_le,f.signed_ge hv hk]

def Necessary (k : Fin n → ℤ) (d : ℝ) (v : Fin n → ℝ) : Prop :=
  0.821 * E k 0 (fun x => |lin v x|) ≤
    0.25012 + 0.821^2/2 - (theta k - 1)/12 + 0.821 * corrCost d √(theta k)

lemma necessary (h : Inner k 0 d) (f : Facts k 0 d)
    (hv : dot v v = 1) (ho : dot (kr k) v = 0)
    {r : ℝ} (hr : 0 < r) (hb : r ≤ 0.821) (hf : ∀ x, lin (kr k + r • v) x ≠ 0)
    (hl : N k * (W (kr k + r • v) / k0^2 - 1) < 0.00001) : Necessary k d v := by
  have hc : N k + theta k / 12 - 1/3 - 0.0001 ≤ moment k (kr k) := f.first
  unfold Necessary
  linarith only [radial_test h.pos hv ho hr hb hf,hc,f.signed_ge hv ho,hl]

end
end Halfspace.Z
