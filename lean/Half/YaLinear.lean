import Half.YaMean

/-! # Testing the two groups of correlations against linear forms -/

namespace Halfspace.Y
open Real Finset
variable {n q : ℕ}

lemma E_form (f : Slice n → Cube q → ℝ) (a : Fin n → ℝ) (b : Fin q → ℝ) :
    E (fun x y => f x y * form a b x y) = dot a (chiX f) + dot b (chiY f) := by
  simp only [form, lin, mul_add, E_add, mul_sum]
  congr 1
  · rw [E_sum, dot]
    refine sum_congr rfl fun i _ => ?_
    simp only [mul_left_comm (f _ _) (a i), E_mul_left, chiX]
  · rw [E_sum, dot]
    refine sum_congr rfl fun j _ => ?_
    simp only [mul_left_comm (f _ _) (b j), E_mul_left, chiY]

lemma dot_groups (a c : Fin n → ℝ) (b d : Fin q → ℝ) :
    (dot a c + dot b d) ^ 2 ≤ (dot a a + dot b b) * (dot c c + dot d d) := by
  have h1 : 2 * dot a c * dot b d ≤ dot a a * dot d d + dot b b * dot c c := by
    have h2 := mul_le_mul (dot_cs a c) (dot_cs b d) (sq_nonneg _) (mul_nonneg (dot_self_nonneg _) (dot_self_nonneg _))
    have h3 := sq_nonneg (dot a a * dot d d - dot b b * dot c c)
    have h4 : 0 ≤ dot a a * dot d d + dot b b * dot c c :=
      add_nonneg (mul_nonneg (dot_self_nonneg _) (dot_self_nonneg _)) (mul_nonneg (dot_self_nonneg _) (dot_self_nonneg _))
    apply le_of_sq_le_sq _ h4
    linarith
  linarith [dot_cs a c, dot_cs b d]

lemma weight_nonneg (f : Slice n → Cube q → ℝ) : 0 ≤ weight f :=
  add_nonneg (dot_self_nonneg _) (dot_self_nonneg _)

lemma weight_ge (f : Slice n → Cube q → ℝ) (a : Fin n → ℝ) (b : Fin q → ℝ) :
    E (fun x y => f x y * form a b x y) ^ 2 ≤ (dot a a + dot b b) * weight f := by
  rw [E_form]
  exact dot_groups _ _ _ _

lemma weight_first (a : Fin n → ℝ) (b : Fin q → ℝ) (h : dot a a + dot b b = 1) :
    E (fun x y => |form a b x y|) ^ 2 ≤ weight (fun x y => Real.sign (form a b x y)) := by
  have hh := weight_ge (fun x y => Real.sign (form a b x y)) a b
  have he (r : ℝ) : Real.sign r * r = |r| := by
    rcases lt_trichotomy r 0 with h | h | h
    · rw [Real.sign_of_neg h, abs_of_neg h]; ring
    · simp [h]
    · rw [Real.sign_of_pos h, abs_of_pos h, one_mul]
  simpa only [he, h, one_mul] using hh

lemma chiX_total (hn : Even n) (f : Slice n → Cube q → ℝ) : ∑ i, chiX f i = 0 := by
  unfold chiX
  rw [← E_sum]
  simp only [← mul_sum, slice_sum hn, mul_zero, E_const]

lemma E_onlyY (g : Cube q → ℝ) : E (fun (_ : Slice n) y => g y) = Ex g := by
  simp only [E, sum_const, card_univ, nsmul_eq_mul]
  have := slice_pos n
  field_simp

lemma E_independent (f : Slice n → ℝ) (g : Cube q → ℝ) :
    E (fun x y => f x * g y) = E (fun x (_ : Cube q) => f x) * Ex g := by
  simp only [E, Ex_mul_left, Ex_const, ← sum_mul, div_mul_eq_mul_div]

end Halfspace.Y
