import Half.YaLinear
import Half.HeadWallis

/-! # Centering the slice coefficients, normalization, and the central binomial mass -/

namespace Halfspace.Y
open Real Finset
variable {n q : ℕ}

lemma pn_even (m : ℕ) : pn (2*m) = tie m := by
  rw [pn, Nat.mul_div_cancel_left _ (by norm_num : 0 < 2), tie,
    Nat.centralBinom_eq_two_mul_choose, pow_mul]
  norm_num

lemma tie_pm (m : ℕ) : tie (m + 1) = pm (2 * ((m : ℝ) + 1)) := by
  induction m with
  | zero => norm_num [pm_two, tie, Nat.centralBinom_eq_two_mul_choose, Nat.choose]
  | succ m ih =>
    have h := pm_rec (show 1 < 2 * ((m : ℝ) + 1) by have := Nat.cast_nonneg (α := ℝ) m; linarith)
    rw [tie_succ (m + 1), ih]
    push_cast
    field_simp
    rw [show 2 * ((m : ℝ) + 1 + 1) = 2 * (m + 1) + 2 by ring]
    linarith

theorem pn_wallis (hn : Even n) (h2 : 2 ≤ n) :
    2 / π ≤ ((n : ℝ) + 1 / 2 + 1 / (8 * n + 4)) * pn n ^ 2 := by
  obtain ⟨m, hm⟩ := hn.two_dvd
  cases m with
  | zero => omega
  | succ m =>
    rw [hm, pn_even, tie_pm]
    push_cast
    have h := Rw_pm (show 1 < 2 * ((m : ℝ) + 1) by have := Nat.cast_nonneg (α := ℝ) m; linarith)
    rw [Rw, show 8 * (2 * ((m : ℝ) + 1) + 1 / 2) = 8 * (2 * (m + 1)) + 4 by ring] at h
    exact h

lemma centered_form (hn : Even n) (a : Fin n → ℝ) (b : Fin q → ℝ) (r : ℝ)
    (x : Slice n) (y : Cube q) : form (fun i => a i - r) b x y = form a b x y := by
  simp only [form, lin, sub_mul, sum_sub_distrib, ← mul_sum, slice_sum hn, mul_zero, sub_zero]

lemma form_scale (a : Fin n → ℝ) (b : Fin q → ℝ) (r : ℝ) (x : Slice n) (y : Cube q) :
    form (r • a) (r • b) x y = r * form a b x y := by rw [form, form, lin_smul, lin_smul, mul_add]

theorem normalized_bound (hn : Even n)
    (h : ∀ (q : ℕ) (a : Fin n → ℝ) (b : Fin q → ℝ), (∑ i, a i) = 0 → dot a a + dot b b = 1 →
      (∀ x y, form a b x y ≠ 0) →
      2 / π < pn n ^ 2 * (n + weight (fun x y => Real.sign (form a b x y)))) : SliceBound n := by
  intro q a b hf
  set r := (∑ i, a i) / n
  let c : Fin n → ℝ := fun i => a i - r
  have hc : ∑ i, c i = 0 := by
    simp only [c, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    by_cases h0 : n = 0
    · subst n; simp
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast h0
    rw [show r = (∑ i, a i) / n from rfl, mul_div_cancel₀ _ hn', sub_self]
  have he : ∀ x y, form c b x y = form a b x y := centered_form hn a b r
  have hp : 0 < dot c c + dot b b := by
    have h1 := dot_self_nonneg c
    have h2 := dot_self_nonneg b
    by_contra! h0
    have cc := (dot_self_eq_zero c).mp (by linarith)
    have bb := (dot_self_eq_zero b).mp (by linarith)
    obtain ⟨x⟩ := slice_nonempty n
    have hx := hf x (fun _ => false)
    rw [← he, cc, bb] at hx
    simp [form] at hx
  set t := (√(dot c c + dot b b))⁻¹
  have ht : 0 < t := by unfold t; positivity
  have hl : dot (t • c) (t • c) + dot (t • b) (t • b) = 1 := by
    rw [dot_smul_left, dot_smul_right, dot_smul_left, dot_smul_right, ← mul_add, ← mul_add, ← mul_assoc,
      ← sq, show t = (√(dot c c + dot b b))⁻¹ from rfl, inv_pow, sq_sqrt hp.le, inv_mul_cancel₀ hp.ne']
  have hz : ∑ i, (t • c) i = 0 := by simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum, hc, mul_zero]
  have hh := h q _ _ hz hl (fun x y => by rw [form_scale, he]; exact mul_ne_zero ht.ne' (hf _ _))
  simpa only [form_scale, he, sign_smul ht] using hh

end Halfspace.Y
