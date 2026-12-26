import Half.XaProfile
import Half.XbHinge
import Half.XbRange

/-! # Testing a perturbed tie with one vector -/

namespace Halfspace.X
open Real Finset

def TieInput (n : ℕ) : Prop :=
  ∀ {k : Fin n → ℤ} {p : Fin 2} {d : ℝ} {A : Finset (Fin n)} {U : Fin n → ℝ},
    Narrow k p d → Estimates k p d → IsHalf A U →
    Even A.card → 2 ≤ A.card → A.card ≤ 44 → (A.card = 2 → p = 0) →
    (N k + dot (kr k) U + dot U U / 2 - 0.011 ≤ Ex (fun x => |lin (kr k + U) x|) / P k) ∧
    (∃ x, lin (kr k + U) x = 0) ∧
    ∀ v : Fin n → ℝ, dot v v = 1 → dot v (kr k + U) = 0 → (A.card = 2 → dot v U = 0) →
      |Ex (fun x => Real.sign (lin (kr k + U) x) * lin v x) / P k| ≤ 0.002 ∧
      0.19 ≤ Ex (fun x => |lin v x| * (if lin (kr k + U) x = 0 then 1 else 0)) / P k

variable {n : ℕ} {k : Fin n → ℤ} {p : Fin 2} {d : ℝ} {A : Finset (Fin n)}
  {U a b L : Fin n → ℝ} {t : ℝ}

/-- At a nonzero level the two forms have the same sign, and the second has
at least the specified fraction of the absolute value of the first. -/
def Aligned (c l t : ℝ) : Prop :=
  (c = 0 → l = 0) ∧ (0 < c → t * c ≤ l) ∧ (c < 0 → l ≤ t * c)

lemma tie_scalar {c l y s : ℝ} (hs : 0 < s) (hb : s ≤ 0.16 * t)
    (hal : Aligned c l t) (hf : l + s * y ≠ 0) :
    |c| + 0.17 * (Real.sign c * y + |y| * (if c = 0 then 1 else 0)) ≤
      Real.sign (l + s * y) * (c + 0.17 * y) := by
  rcases lt_trichotomy c 0 with h | h | h
  · rw [abs_of_neg h, Real.sign_of_neg h, ite_eq_right h.ne]
    rcases lt_or_gt_of_ne hf with h1 | h1
    · rw [Real.sign_of_neg h1]; linarith
    rw [Real.sign_of_pos h1]
    have h2 := hal.2.2 h
    have h3 : 0 < t := by linarith
    apply le_of_mul_le_mul_left _ hs
    nlinarith [mul_le_mul_of_nonpos_right (show s ≤ 0.17 * t by linarith) h.le]
  · rw [hal.1 h, zero_add, sign_smul hs, h]
    simp only [abs_zero, Real.sign_zero, zero_mul, zero_add, ite_true, mul_one]
    rw [mul_left_comm, sign_mul_abs']
  · rw [abs_of_pos h, Real.sign_of_pos h, ite_eq_right h.ne']
    rcases lt_or_gt_of_ne hf with h1 | h1
    · rw [Real.sign_of_neg h1]
      have h2 := hal.2.1 h
      have h3 : 0 < t := by linarith
      apply le_of_mul_le_mul_left _ hs
      nlinarith [mul_le_mul_of_nonneg_right (show s ≤ 0.17 * t by linarith) h.le]
    rw [Real.sign_of_pos h1]; linarith

lemma weight_test (a v : Fin n → ℝ) {r : ℝ} (hr : 0 < r) :
    2 * (Ex (fun x => Real.sign (lin a x) * lin v x) / r) - dot v v ≤ W a / r ^ 2 := by
  let g : Fin n → ℝ := fun i => Ex fun x => Real.sign (lin a x) * sg (x i)
  have hh := dot_self_nonneg (g - r • v)
  rw [dot_sub_self, dot_smul_right, dot_smul_left, dot_smul_right, dot_comm g v] at hh
  rw [Ex_mul_lin]
  change 2 * (dot v g / r) - dot v v ≤ (∑ i, g i ^ 2) / r ^ 2
  rw [← dot_self_eq]
  field_simp
  linarith

lemma tie_gain (input : TieInput n) (h : Narrow k p d) (he : Estimates k p d)
    (hu : IsHalf A U) (ha : Even A.card) (h₂ : 2 ≤ A.card) (h₄ : A.card ≤ 44)
    (hp : A.card = 2 → p = 0) (hf : ∀ x, lin a x ≠ 0)
    (heq : a = L + b) (hb : √(dot b b) ≤ 0.16 * t)
    (ho : dot b (kr k + U) = 0) (ho' : A.card = 2 → dot b U = 0)
    (hal : ∀ x, Aligned (lin (kr k + U) x) (lin L x) t) :
    0.005 ≤ N k * (W a / k0 ^ 2 - 1) := by
  obtain ⟨h1, ⟨x, hx⟩, h2⟩ := input h he hu ha h₂ h₄ hp
  have hn : b ≠ 0 := by
    intro h0
    have h3 := hf x
    rw [heq, h0, add_zero] at h3
    exact h3 ((hal x).1 hx)
  let v := hat b
  have hv : dot v v = 1 := hat_self hn
  have hov : dot v (kr k + U) = 0 := by rw [show v = hat b from rfl, hat_dot, ho, mul_zero]
  obtain ⟨h3, h4⟩ := h2 v hv hov (fun hh => by rw [show v = hat b from rfl, hat_dot, ho' hh, mul_zero])
  set C := kr k + U
  have hpt (y : Cube n) : |lin C y| + 0.17 * (Real.sign (lin C y) * lin v y +
      |lin v y| * (if lin C y = 0 then 1 else 0)) ≤ Real.sign (lin a y) * lin (C + (0.17 : ℝ) • v) y := by
    have hlin : lin a y = lin L y + √(dot b b) * lin v y := by rw [heq, lin_add, lin_hat b y]
    rw [hlin, lin_add C ((0.17 : ℝ) • v), lin_smul]
    exact tie_scalar (hat_pos hn) hb (hal y) (hlin ▸ hf y)
  have hr := Ppos h.pos
  have hh := div_le_div_of_nonneg_right (Ex_mono hpt) hr.le
  rw [Ex_add, Ex_mul_left, Ex_add, add_div, mul_div_assoc, add_div] at hh
  have hw := weight_test a (C + (0.17 : ℝ) • v) hr
  rw [scaled_W h.toProfile, dot_add_self, dot_smul_right, dot_comm C v, hov,
    dot_smul_left, dot_smul_right, hv] at hw
  have hcc : dot C C = N k + 2 * dot (kr k) U + dot U U := by
    rw [show C = kr k + U from rfl, dot_add_self, dot_self_eq (kr k), N]
  linarith only [hcc, hh, hw, h1, (abs_le.mp h3).1, h4]

end Halfspace.X
