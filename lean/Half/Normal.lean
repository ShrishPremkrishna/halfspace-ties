import Half.Basic

/-! # Normal forms of `k + w` near a tie -/

namespace Halfspace

open Real Finset

variable {n : ℕ}

theorem dot_pair (a : Fin n → ℝ) {i j : Fin n} (s s' : ℝ) :
    dot a (fun l => (if l = i then s else 0) + (if l = j then s' else 0)) = a i * s + a j * s' := by
  simp [dot, mul_add, sum_add_distrib]

theorem IsPair.dot_self {u : Fin n → ℝ} (hu : IsPair u) : dot u u = 2 := by
  obtain ⟨i, j, s, s', hij, hs, hs', rfl⟩ := hu
  rw [dot_pair]
  simp only [ite_eq_right hij, ite_eq_right hij.symm, ite_true]
  rcases hs with rfl | rfl <;> rcases hs' with rfl | rfl <;> norm_num

theorem IsPair.abs_dot_le {u : Fin n → ℝ} (hu : IsPair u) {a : Fin n → ℝ} {q : ℝ} (h : ∀ i, |a i| ≤ q) : |dot a u| ≤ 2 * q := by
  obtain ⟨i, j, s, s', hij, hs, hs', rfl⟩ := hu
  rw [dot_pair]
  have e : ∀ (y s : ℝ), s = 1 ∨ s = -1 → |y * s| = |y| := by rintro y s (rfl | rfl) <;> simp
  calc _ ≤ |a i * s| + |a j * s'| := abs_add_le _ _
    _ ≤ _ := by rw [e _ _ hs, e _ _ hs']; linarith [h i, h j]

/-- Near a pair: subtract the components along `k` and `u`, and scale. -/
theorem decomp_one (k u r : Fin n → ℝ) {η t : ℝ} (hu : dot u u = 2) (hN : 3 ≤ dot k k) (hk : 4 * dot k u ^ 2 ≤ dot k k)
    (hη : 0 < η) (hη' : η ≤ 1 / 1000) (ht : 0 < t) (ht' : t ≤ 1 / 2 + η) (hr : dot r r ≤ (η * t) ^ 2) :
    ∃ (l t' : ℝ) (b : Fin n → ℝ), 0 < l ∧ k + t • u + r = l • (k + t' • u + b) ∧ dot b k = 0 ∧ dot b u = 0 ∧
      0 < t' ∧ t' ≤ 3 / 5 ∧ dot b b ≤ (4 * η * t') ^ 2 := by
  set N := dot k k with hNd
  set κ := dot k u with hκ
  set A := dot r k with hA
  set R := dot r u with hR
  set q := η * t with hq
  have q0 : 0 < q := mul_pos hη ht
  have q1 : q ≤ 1 / 1000 := by rw [hq]; nlinarith
  have hA2 : A ^ 2 ≤ q ^ 2 * N := (dot_cs r k).trans (mul_le_mul_of_nonneg_right hr (by linarith))
  have hR2 : R ^ 2 ≤ 2 * q ^ 2 := by have := dot_cs r u; rw [hu] at this; linarith
  set E := 2 * N - κ ^ 2 with hE
  have E0 : 7 / 4 * N ≤ E := by linarith
  have Ep : 0 < E := by linarith
  set α := (2 * A - κ * R) / E with hα
  set γ := (N * R - κ * A) / E with hγ
  have a1 : α ^ 2 ≤ q ^ 2 := by
    rw [hα, div_pow, div_le_iff₀ (by positivity)]
    have h1 : (2 * A - κ * R) ^ 2 ≤ 2 * (4 * A ^ 2 + κ ^ 2 * R ^ 2) := by nlinarith [sq_nonneg (2 * A + κ * R)]
    have h2 : κ ^ 2 * R ^ 2 ≤ (N / 4) * (2 * q ^ 2) := mul_le_mul (by linarith) hR2 (sq_nonneg _) (by linarith)
    have h3 : (7 / 4 * N) ^ 2 ≤ E ^ 2 := pow_le_pow_left₀ (by linarith) E0 2
    have h4 : 9 * N ≤ (7 / 4 * N) ^ 2 := by nlinarith
    calc _ ≤ q ^ 2 * (9 * N) := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left (h4.trans h3) (sq_nonneg _)
  have g1 : γ ^ 2 ≤ (2 * q) ^ 2 := by
    rw [hγ, div_pow, div_le_iff₀ (by positivity)]
    have h1 : (N * R - κ * A) ^ 2 ≤ 2 * (N ^ 2 * R ^ 2 + κ ^ 2 * A ^ 2) := by nlinarith [sq_nonneg (N * R + κ * A)]
    have h2 : κ ^ 2 * A ^ 2 ≤ (N / 4) * (q ^ 2 * N) := mul_le_mul (by linarith) hA2 (sq_nonneg _) (by linarith)
    have h5 : N ^ 2 * R ^ 2 ≤ N ^ 2 * (2 * q ^ 2) := mul_le_mul_of_nonneg_left hR2 (sq_nonneg _)
    have h3 : (7 / 4 * N) ^ 2 ≤ E ^ 2 := pow_le_pow_left₀ (by linarith) E0 2
    calc _ ≤ (2 * q) ^ 2 * (9 / 8 * N ^ 2) := by linarith
      _ ≤ (2 * q) ^ 2 * E ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg _)
  obtain ⟨a2, a3⟩ := abs_le.1 (abs_le_of_sq_le_sq a1 q0.le)
  obtain ⟨g2, g3⟩ := abs_le.1 (abs_le_of_sq_le_sq g1 (by linarith))
  have q2 : q ≤ t / 1000 := by rw [hq]; nlinarith
  have l0 : 0 < 1 + α := by linarith
  set b := r - α • k - γ • u with hb
  have b1 : dot b k = 0 := by
    rw [hb, dot_sub_left, dot_sub_left, dot_smul_left, dot_smul_left, dot_comm u k, ← hA, ← hκ, ← hNd, hα, hγ]
    field_simp; rw [hE]; ring
  have b2 : dot b u = 0 := by
    rw [hb, dot_sub_left, dot_sub_left, dot_smul_left, dot_smul_left, hu, ← hR, ← hκ, hα, hγ]
    field_simp; rw [hE]; ring
  have b3 : dot b b ≤ q ^ 2 := by
    have e : r = b + (α • k + γ • u) := by rw [hb]; abel
    have h0 : dot b (α • k + γ • u) = 0 := by rw [dot_add_right, dot_smul_right, dot_smul_right, b1, b2]; ring
    have : dot r r = dot b b + dot (α • k + γ • u) (α • k + γ • u) := by
      conv_lhs => rw [e]
      rw [dot_add_self, h0]; ring
    linarith [dot_self_nonneg (α • k + γ • u)]
  refine ⟨1 + α, (t + γ) / (1 + α), (1 + α)⁻¹ • b, l0, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [smul_add, smul_add, smul_smul, smul_smul, mul_inv_cancel₀ l0.ne', mul_div_cancel₀ _ l0.ne', one_smul, hb]; module
  · rw [dot_smul_left, b1, mul_zero]
  · rw [dot_smul_left, b2, mul_zero]
  · exact div_pos (by linarith) l0
  · rw [div_le_iff₀ l0]; linarith
  · rw [dot_smul_left, dot_smul_right, ← mul_assoc, ← sq, inv_pow, mul_div_assoc', div_pow, ← div_eq_inv_mul]
    refine div_le_div_of_nonneg_right (b3.trans (pow_le_pow_left₀ q0.le ?_ 2)) (sq_nonneg _)
    rw [hq, mul_assoc, mul_comm 4 (η * _), mul_assoc]; exact mul_le_mul_of_nonneg_left (by linarith) hη.le

/-- Near halves: subtract the component along `l0 = k + v`, and scale. -/
theorem decomp_two (l0 r : Fin n → ℝ) {η : ℝ} (hN : 1 ≤ dot l0 l0) (hη : 0 < η) (hη' : η ≤ 1 / 2) (hr : dot r r ≤ η ^ 2) :
    ∃ (l : ℝ) (b : Fin n → ℝ), 0 < l ∧ l0 + r = l • (l0 + b) ∧ dot b l0 = 0 ∧ dot b b ≤ (2 * η) ^ 2 := by
  set L := dot l0 l0 with hL
  set α := dot r l0 / L with hα
  have L0 : 0 < L := by linarith
  have a1 : α ^ 2 ≤ η ^ 2 := by
    rw [hα, div_pow, div_le_iff₀ (by positivity)]
    have := dot_cs r l0
    calc _ ≤ η ^ 2 * L := this.trans (mul_le_mul_of_nonneg_right hr L0.le)
      _ ≤ _ := mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg _)
  obtain ⟨a2, a3⟩ := abs_le.1 (abs_le_of_sq_le_sq a1 hη.le)
  have l1 : 1 / 2 ≤ 1 + α := by linarith
  set b := r - α • l0 with hb
  have b1 : dot b l0 = 0 := by rw [hb, dot_sub_left, dot_smul_left, ← hL, hα]; field_simp; ring
  have b3 : dot b b ≤ η ^ 2 := by
    have e : r = b + α • l0 := by rw [hb]; abel
    have : dot r r = dot b b + α ^ 2 * L := by
      conv_lhs => rw [e]
      rw [dot_add_self, dot_smul_right, dot_smul_left, dot_smul_right, b1, ← hL]; ring
    nlinarith [mul_nonneg (sq_nonneg α) L0.le]
  refine ⟨1 + α, (1 + α)⁻¹ • b, by linarith, ?_, ?_, ?_⟩
  · rw [smul_add, smul_smul, mul_inv_cancel₀ (by linarith), one_smul, hb]; module
  · rw [dot_smul_left, b1, mul_zero]
  · rw [dot_smul_left, dot_smul_right, ← mul_assoc, ← sq, inv_pow, ← div_eq_inv_mul, div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg η, mul_self_nonneg (η * (1 + α)), mul_le_mul l1 l1 (by norm_num) (by linarith)]

end Halfspace
