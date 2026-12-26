import Half.YbExtract

/-! # Exclude every direction close to an integer pair -/

namespace Halfspace.Y
open Real Finset
noncomputable section
variable {n q : ℕ} {a : Fin n → ℝ} {b : Fin q → ℝ}

lemma signed_le {s t : ℝ} (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) (x y : ℝ) :
    |x*s+y*t| ≤ |x|+|y| := by
  refine (abs_add_le _ _).trans ?_
  rcases hs with rfl|rfl <;> rcases ht with rfl|rfl <;> simp

lemma close_mixed (hn : 12 ≤ n) (he : Even n) (ha : ∑ i, a i = 0) (hv : dot a a + dot b b = 1)
    (hf : ∀ x y, form a b x y ≠ 0) (i : Fin n) (j : Fin q)
    (h : 0.962*√(2-1/(n:ℝ)) ≤ |a i| + |b j|) :
    0.51 < weight (fun x y => Real.sign (form a b x y)) := by
  have hn' : (12:ℝ) ≤ n := by exact_mod_cast hn
  have h₀ : (0:ℝ) < n := by linarith
  have h₁ : 0 < 2-1/(n:ℝ) := by rw [sub_pos,div_lt_iff₀ h₀]; linarith
  have hA : 0.69 ≤ 1/√(2-1/(n:ℝ)) := by
    rw [le_div_iff₀ (sqrt_pos.mpr h₁)]
    nlinarith [sq_sqrt h₁.le, show (0:ℝ) ≤ 1/n by positivity]
  have hB : 0.20 ≤ m0 n/2 - 1/(2*((n:ℝ)-1)) := by
    have h' : 1/(2*((n:ℝ)-1)) ≤ 0.1 := by rw [div_le_iff₀ (by linarith)]; linarith
    linarith [m0_lb (show 10 ≤ n by omega)]
  exact close_weight hA hB (weight_nonneg _) (fun t ht hrt =>
    mixed_pair (by omega) he ha hv hf i j _ t (by norm_num) ht hrt h)

lemma close_slice (hn : 12 ≤ n) (he : Even n) (ha : ∑ i, a i = 0) (hv : dot a a + dot b b = 1)
    (hf : ∀ x y, form a b x y ≠ 0) (i j : Fin n) (hij : i ≠ j) (s t : ℝ)
    (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1)
    (h : 0.962*√(2-(s+t)^2/n) ≤ |a i*s + a j*t|) :
    0.51 < weight (fun x y => Real.sign (form a b x y)) := by
  have hn' : (12:ℝ) ≤ n := by exact_mod_cast hn
  have h₁ : 0 < (n:ℝ)-1 := by linarith
  by_cases hst : s = t
  · have hp : 0.962*√(2-4/(n:ℝ)) ≤ |a i + a j| := by
      rw [show (s+t)^2 = 4 by grind, ← hst, ← add_mul, abs_mul, show |s| = 1 by
        rcases hs with rfl|rfl <;> norm_num, mul_one] at h
      exact h
    have hB : 0.20 ≤ (n:ℝ)*m0 (n-2)/(2*(n-1)) := by
      rw [le_div_iff₀ (by positivity)]
      linarith [mul_le_mul_of_nonneg_left (m0_lb (show 10 ≤ n-2 by omega)) (show 0 ≤ (n:ℝ) by positivity)]
    exact close_weight (by linarith [m0_lb (show 10 ≤ n by omega)] : 0.69 ≤ m0 n) hB
      (weight_nonneg _) (fun t ht hrt => same_pair (by omega) he ha hv hf i j hij _ t (by norm_num) ht hrt hp)
  · have hp : 0.962*√2 ≤ |a i - a j| := by
      rw [show t = -s by grind, add_neg_cancel, zero_pow (by norm_num), zero_div, sub_zero,
        mul_neg, ← sub_eq_add_neg, ← sub_mul, abs_mul, show |s| = 1 by rcases hs with rfl|rfl <;> norm_num,
        mul_one] at h
      exact h
    have hA : 0.69 ≤ (n:ℝ)/(√2*(n-1)) := by
      rw [le_div_iff₀ (by positivity)]
      have h' : √2 ≤ 1.42 := sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      linarith [mul_le_mul_of_nonneg_right h' h₁.le]
    exact close_weight hA le_rfl (weight_nonneg _) (fun t ht hrt =>
      opposite_pair hn he ha hv hf i j hij _ t (by norm_num) ht hrt hp)

theorem pair_close (hn : 12 ≤ n) (he : Even n) (ha : ∑ i, a i = 0) (hv : dot a a + dot b b = 1)
    (hf : ∀ x y, form a b x y ≠ 0) (l : Fin n → ℤ) (k : Fin q → ℤ)
    (h2 : (∑ i, (l i : ℝ)^2) + (∑ i, (k i : ℝ)^2) = 2) (r : ℝ)
    (hr : dot (a - r • (fun i => (l i : ℝ) - (∑ j, (l j : ℝ)) / n))
              (a - r • (fun i => (l i : ℝ) - (∑ j, (l j : ℝ)) / n)) +
          dot (b - r • (fun i => (k i : ℝ))) (b - r • (fun i => (k i : ℝ))) ≤ 2.4 * 0.031) :
    0.51 < weight (fun x y => Real.sign (form a b x y)) := by
  have hh := close_proj (by omega) ha hv (fun i => (l i : ℝ)) (fun i => (k i : ℝ))
    (by simpa only [dot_self_eq] using h2) r hr
  obtain ⟨i,j,s,t,hij,hs,ht,h⟩ := extract_two (Sum.elim l k) (by simpa [Fintype.sum_sum_type] using h2)
  have hsum := h (Sum.elim (fun _ => 1) (fun _ => 0))
  have hdot := h (Sum.elim a b)
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, one_mul, zero_mul, sum_const_zero, add_zero] at hsum hdot
  unfold dot at hh
  rw [hsum, hdot] at hh
  rcases i with i|i <;> rcases j with j|j <;>
    simp only [Sum.elim_inl, Sum.elim_inr, one_mul, zero_mul, add_zero, zero_add] at hh
  · exact close_slice hn he ha hv hf i j (fun e => hij (by rw [e])) s t hs ht hh
  · rw [show s^2 = 1 by grind] at hh
    exact close_mixed hn he ha hv hf i j (hh.trans (signed_le hs ht _ _))
  · rw [show t^2 = 1 by grind,add_comm (b i*s)] at hh
    exact close_mixed hn he ha hv hf j i (hh.trans (signed_le ht hs _ _))
  · rw [zero_pow (by norm_num),zero_div,sub_zero] at hh
    have hA : 0.69 ≤ 1/√2 := by rw [le_div_iff₀ (by positivity)]; nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    have hB : 0.20 ≤ m0 n/2 := by linarith [m0_lb (show 10 ≤ n by omega)]
    exact close_weight hA hB (weight_nonneg _) (fun r hr hrt =>
      free_pair (by omega) he ha hv hf i j (fun e => hij (by rw [e])) _ r (by norm_num) hr hrt (hh.trans (signed_le hs ht _ _)))

end
end Halfspace.Y
