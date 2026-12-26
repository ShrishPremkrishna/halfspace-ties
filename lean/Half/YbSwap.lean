import Half.Cube

/-! # Ordered sums of differences along swaps and free flips -/

namespace Halfspace.Y
open Real Finset
variable {n : ℕ} {a : Fin n → ℝ} {x : Cube n}

lemma swap_diff (a : Fin n → ℝ) (x : Cube n) (i j : Fin n) :
    lin a x - lin a (x ∘ Equiv.swap i j) = (a i-a j)*(sg (x i)-sg (x j)) := by
  have h (l : Fin n) : a l * sg (x l) - a l * sg ((x ∘ Equiv.swap i j) l) =
      (if l = i then a i * (sg (x i)-sg (x j)) else 0) -
      (if l = j then a j * (sg (x i)-sg (x j)) else 0) := by
    by_cases hi : l = i
    · subst l; by_cases hj : i = j
      · subst j; simp
      · simp [hj, mul_sub]
    by_cases hj : l = j
    · subst l; simp [hi]; ring
    simp [hi, hj, Equiv.swap_apply_of_ne_of_ne hi hj]
  simp only [lin, ← sum_sub_distrib, h]
  rw [sum_sub_distrib]; simp [sub_mul]

lemma swaps_sum (ha : ∑ i, a i = 0) (hx : ∑ i, sg (x i) = 0) :
    ∑ i, ∑ j, (a i-a j)*(sg (x i)-sg (x j)) = 2*n*lin a x := by
  have h (i : Fin n) : ∑ j, (a i-a j)*(sg (x i)-sg (x j)) =
      n * (a i * sg (x i)) + lin a x := by
    simp only [sub_mul, mul_sub, sum_sub_distrib, ← mul_sum, ← sum_mul, ha, hx, sum_const,
      card_univ, Fintype.card_fin, nsmul_eq_mul, lin]; ring
  simp only [h, sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, lin]
  ring

lemma swaps_sq (ha : ∑ i, a i = 0) (hx : ∑ i, sg (x i) = 0) :
    ∑ i, ∑ j, ((a i-a j)*(sg (x i)-sg (x j)))^2 = 4*n*dot a a + 4*(lin a x)^2 := by
  have h (i j : Fin n) : ((a i-a j)*(sg (x i)-sg (x j)))^2 =
      2*a i^2 + 2*a j^2 - 4*a i*a j - 2*a i^2*sg (x i)*sg (x j) -
      2*sg (x i)*(a j^2*sg (x j)) + 4*(a i*sg (x i))*(a j*sg (x j)) := by
    rw [mul_pow, sub_sq (sg (x i)), sg_sq, sg_sq]; ring
  have he (i : Fin n) : ∑ j, ((a i-a j)*(sg (x i)-sg (x j)))^2 =
      2*(n:ℝ)*a i^2 + 2*dot a a - 2*sg (x i)*(∑ j, a j^2*sg (x j)) + 4*(a i*sg (x i))*lin a x := by
    rw [dot_self_eq, lin]
    simp only [h, sum_add_distrib, sum_sub_distrib, ← mul_sum, ha, hx, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul]; ring
  rw [sum_congr rfl fun i _ => he i]
  simp only [sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, hx, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, lin, dot_self_eq]
  ring

lemma swaps_four (ha : ∑ i, a i = 0) :
    8 * dot a a ^ 2 ≤ ∑ i, ∑ j, (a i - a j)^4 := by
  have h (i j : Fin n) : (a i-a j)^4 = a i^4 + a j^4 - 4*a i^3*a j - 4*a i*a j^3 + 6*a i^2*a j^2 := by ring
  have he : ∑ i, ∑ j, (a i-a j)^4 = 2*n*(∑ i, a i^4) + 6*dot a a^2 := by
    simp only [h, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, ha, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul, dot_self_eq]
    ring
  have hc := sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin n => (1:ℝ)) (fun i => a i^2)
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin, mul_one, ← pow_mul] at hc
  rw [he, dot_self_eq]
  norm_num at hc; linarith

lemma flips_sum (b : Fin n → ℝ) (x : Cube n) : ∑ i, (lin b x - lin b (fl i x)) = 2 * lin b x := by
  simp only [lin_fl, sub_sub_cancel, ← mul_sum]; rfl

lemma flips_sq (b : Fin n → ℝ) (x : Cube n) : ∑ i, (lin b x - lin b (fl i x))^2 = 4 * dot b b := by
  simp only [lin_fl, sub_sub_cancel, mul_pow, sg_sq, mul_one, ← mul_sum, dot_self_eq]; norm_num

end Halfspace.Y
