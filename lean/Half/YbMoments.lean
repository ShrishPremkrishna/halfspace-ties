import Half.YbFourth
import Half.YaLinear

/-! # The lower and inverse estimates on the product -/

namespace Halfspace.Y
open Real Finset
noncomputable section
variable {n q : ℕ} {a : Fin n → ℝ} {b : Fin q → ℝ}

lemma abs_moment_cs (f : TestFn n q) :
    E (fun x y => f x y ^ 2)^2 ≤ E (fun x y => |f x y|) * E (fun x y => |f x y|^3) := by
  have h := E_cs (fun x y => √|f x y|) (fun x y => √|f x y| * |f x y|)
  have e (u : ℝ) : √|u| * (√|u| * |u|) = u^2 := by rw [← mul_assoc, mul_self_sqrt (abs_nonneg _), ← sq, sq_abs]
  have e' (u : ℝ) : (√|u| * |u|)^2 = |u|^3 := by rw [mul_pow, sq_sqrt (abs_nonneg _)]; ring
  simp only [e, e', sq_sqrt (abs_nonneg _)] at h
  exact h

theorem form_lower (hn : 4 ≤ n) (he : Even n) (ha : ∑ i, a i = 0) (b : Fin q → ℝ) :
    m0 n * √(dot a a + dot b b) ≤ E (fun x y => |form a b x y|) := by
  have hh := abs_moment_cs (form a b)
  rw [form_second he ha] at hh
  have hm := E_nonneg (f := fun x y => |form a b x y|) (fun _ _ => abs_nonneg _)
  exact moment_lower hn (dot_self_nonneg a) (dot_self_nonneg b) hm
    (hh.trans (mul_le_mul_of_nonneg_left (form_third hn he ha b) hm))

theorem inverse_moment (hn : 4 ≤ n) (he : Even n) (ha : ∑ i, a i = 0) (hv : dot a a + dot b b = 1) :
    E (fun x y => let z := |form a b x y| / scale n (dot a a)
                  z*(z-1)^2) ≤
      ((n:ℝ)-1)/n * weight (fun x y => Real.sign (form a b x y)) - ((n:ℝ)-2)/(2*(n-1)) := by
  let d := scale n (dot a a)
  have hd : 0 < d := scale_pos hn (dot_self_nonneg _)
  have e (t : ℝ) : |t|/d * (|t|/d-1)^2 = |t|^3/d^3 - 2*t^2/d^2 + |t|/d := by
    rw [← sq_abs t]; ring
  have h₁ : scale n (dot a a)^2 = 2*(dot b b+n*dot a a/(n-2)) := by
    have hh : (4:ℝ) ≤ n := by exact_mod_cast hn
    have h₂ : 0 < (n:ℝ)-2 := by linarith
    rw [scale_sq hn (dot_self_nonneg _), show dot b b = 1-dot a a by linarith]
    field_simp; ring
  have h₂ := form_third hn he ha b
  rw [← h₁] at h₂
  let M := √(weight (fun x y => Real.sign (form a b x y)))
  have h₃ : E (fun x y => |form a b x y|) ≤ M := le_sqrt_of_sq_le (weight_first a b hv)
  have h₄ := inverse_alg hn (dot_self_nonneg a) h₃ h₂
  rw [show M^2 = _ from sq_sqrt (weight_nonneg _)] at h₄
  change E (fun x y => |form a b x y|/d * (|form a b x y|/d-1)^2) ≤ _
  simp only [e, E_add, E_sub, E_div, E_mul_left, form_second he ha]
  rw [show dot b b = 1-dot a a by linarith]
  exact h₄

end
end Halfspace.Y
