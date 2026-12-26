import Half.ZaPeak

/-! # Two adjacent positive peaks cannot both have large Gaussian factors -/

namespace Halfspace.Z
open Real
noncomputable section

def g (x : ℝ) := exp (-0.48 * x ^ 2)

lemma g_upper {x a : ℝ} (ha : 0 ≤ a) (h : a ≤ x) :
    g x ≤ (1 + 0.48 * a ^ 2 / 128)⁻¹ ^ 128 := by
  rw [g, neg_mul, exp_neg, inv_pow, inv_le_inv₀ (exp_pos _) (by positivity)]
  have hh := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 0.48 * a ^ 2 / 128 + 1)
    (add_one_le_exp _) 128
  rw [← exp_natCast_mul, add_comm] at hh
  refine hh.trans (exp_le_exp.mpr ?_)
  push_cast
  linarith [pow_le_pow_left₀ ha h 2]

lemma g_first {x : ℝ} (hx : 0.82 * π ≤ x) : g x ≤ 0.0431 := by
  refine (g_upper (by norm_num : (0 : ℝ) ≤ 2.576) (by linarith [pi_gt_d4] : 2.576 ≤ x)).trans ?_
  norm_num

lemma g_second {x : ℝ} (hx : 0.58 * π ≤ x) : g x ≤ 0.206 := by
  refine (g_upper (by norm_num : (0 : ℝ) ≤ 1.822) (by linarith [pi_gt_d4] : 1.822 ≤ x)).trans ?_
  norm_num

lemma g_cell {x y a b : ℝ} (h : 2.57 ≤ x + y)
    (ha : 0 ≤ a) (hb : b ≤ 2.57) (hx : a ≤ x) (hx' : x ≤ b)
    (c : (1 + 0.48 * a ^ 2 / 128)⁻¹ ^ 128 +
        (1 + 0.48 * (2.57 - b) ^ 2 / 128)⁻¹ ^ 128 ≤ 1.07) : g x + g y ≤ 1.07 :=
  (add_le_add (g_upper ha hx) (g_upper (sub_nonneg.mpr hb) (by linarith : 2.57 - b ≤ y))).trans c

set_option maxHeartbeats 1000000 in
lemma g_ordered {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (h : 2.57 ≤ x + y) :
    g x + g y ≤ 1.07 := by
  rcases le_total x 0.1 with h1 | h1
  · exact g_cell h (by norm_num) (by norm_num) hx h1 (by norm_num)
  rcases le_total x 0.2 with h2 | h2
  · exact g_cell h (by norm_num) (by norm_num) h1 h2 (by norm_num)
  rcases le_total x 0.3 with h3 | h3
  · exact g_cell h (by norm_num) (by norm_num) h2 h3 (by norm_num)
  rcases le_total x 0.4 with h4 | h4
  · exact g_cell h (by norm_num) (by norm_num) h3 h4 (by norm_num)
  rcases le_total x 0.5 with h5 | h5
  · exact g_cell h (by norm_num) (by norm_num) h4 h5 (by norm_num)
  rcases le_total x 0.6 with h6 | h6
  · exact g_cell h (by norm_num) (by norm_num) h5 h6 (by norm_num)
  rcases le_total x 0.7 with h7 | h7
  · exact g_cell h (by norm_num) (by norm_num) h6 h7 (by norm_num)
  rcases le_total x 0.8 with h8 | h8
  · exact g_cell h (by norm_num) (by norm_num) h7 h8 (by norm_num)
  rcases le_total x 0.9 with h9 | h9
  · exact g_cell h (by norm_num) (by norm_num) h8 h9 (by norm_num)
  rcases le_total x 1.0 with h10 | h10
  · exact g_cell h (by norm_num) (by norm_num) h9 h10 (by norm_num)
  rcases le_total x 1.1 with h11 | h11
  · exact g_cell h (by norm_num) (by norm_num) h10 h11 (by norm_num)
  rcases le_total x 1.2 with h12 | h12
  · exact g_cell h (by norm_num) (by norm_num) h11 h12 (by norm_num)
  rcases le_total x 1.3 with h13 | h13
  · exact g_cell h (by norm_num) (by norm_num) h12 h13 (by norm_num)
  have h0 : (0 : ℝ) ≤ 1.3 := by norm_num
  refine (add_le_add (g_upper h0 h13) (g_upper h0 (h13.trans hxy))).trans ?_
  norm_num

lemma g_pair {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : 0.82 * π ≤ x + y) :
    g x + g y ≤ 1.07 := by
  rcases le_total x y with hxy | hxy
  · exact g_ordered hx hxy (by linarith [pi_gt_d4])
  rw [add_comm]
  exact g_ordered hy hxy (by linarith [pi_gt_d4])

end
end Halfspace.Z
