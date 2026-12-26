import Half.YaEnumerate

/-! # The strict slice inequalities at two and four -/

namespace Halfspace.Y
open Real Finset

lemma slice_two : SliceBound 2 := by
  intro q a b hf
  change 2 / π < pn 2 ^ 2 * ((2 : ℕ) + weight (rule a b))
  have h := shift_weight b (s := lin a twoA.val) (hf twoA)
  rw [weight_two]
  have hp : pn 2 = 1 / 2 := by norm_num [pn, Nat.choose]
  rw [hp]
  push_cast
  have h1 : 2 / π < 0.636625 := by rw [div_lt_iff₀ pi_pos]; linarith [pi_gt_d6]
  linarith [sq_nonneg (bias b (lin a twoA.val))]

lemma distances {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    |x-y| + |x-z| + |y-z| ≤ 4 * (x ^ 2 + y ^ 2 + z ^ 2) + 1 / 4 := by
  have h1 := sq_nonneg (x - 1 / 4)
  have h2 := sq_nonneg (y - 1 / 4)
  have h3 := sq_nonneg (z - 1 / 4)
  rcases abs_choice (x-y) with a | a <;> rcases abs_choice (x-z) with b | b <;>
    rcases abs_choice (y-z) with c | c <;> rw [a,b,c] <;>
      linarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]

lemma combine_three {q : ℕ} (b : Fin q → ℝ) {s t u : ℝ}
    (hs : Free b s) (ht : Free b t) (hu : Free b u) :
    0.74 ^ 2 - 1 / 144 ≤ 4 / 9 * (bias b s ^ 2 + bias b t ^ 2 + bias b u ^ 2) +
      dot (vec b s + vec b t + vec b u) (vec b s + vec b t + vec b u) / 9 := by
  have h₁ := two_shifts b hs ht
  have h₂ := two_shifts b hs hu
  have h₃ := two_shifts b ht hu
  have d₁ := vec_diff b s t
  have d₂ := vec_diff b s u
  have d₃ := vec_diff b t u
  have hd := distances (bias_positive b s) (bias_positive b t) (bias_positive b u)
  rw [bias_abs, bias_abs, bias_abs] at hd
  rw [dot_add_self] at h₁ h₂ h₃
  rw [dot_sub_self] at d₁ d₂ d₃
  rw [dot_add_self, dot_add_self, dot_add_left]
  linarith

lemma slice_four : SliceBound 4 := by
  intro q a b hf
  change 2 / π < pn 4 ^ 2 * ((4 : ℕ) + weight (rule a b))
  have h := combine_three b (s := lin a fourA.val) (t := lin a fourB.val) (u := lin a fourC.val)
    (hf fourA) (hf fourB) (hf fourC)
  have hp : pn 4 = 3 / 8 := by norm_num [pn, Nat.choose]
  rw [weight_four, hp]
  push_cast
  have h1 : 2 / π < 0.637 := by rw [div_lt_iff₀ pi_pos]; linarith [pi_gt_d2]
  linarith

end Halfspace.Y
