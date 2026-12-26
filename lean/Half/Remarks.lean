import Half.Main
import Half.Fold

/-! # The hypotheses of the theorem can be met, for every `δ` -/

namespace Halfspace

open Real Finset

/-- Majority on an odd number of coordinates: a unit vector with small equal coefficients and no ties. -/
theorem exists_regular {δ : ℝ} (hδ : 0 < δ) : ∃ (n : ℕ) (a : Fin n → ℝ), ∑ i, a i ^ 2 = 1 ∧ (∀ i, |a i| ≤ δ) ∧ ∀ x, lin a x ≠ 0 := by
  obtain ⟨k, hk⟩ := exists_nat_ge (1 / δ ^ 2)
  set n := 2 * k + 1 with hn
  have n0 : (0 : ℝ) < n := by rw [hn]; positivity
  have hkn : 1 / δ ^ 2 ≤ n := hk.trans (by rw [hn]; push_cast; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
  have r0 : 0 < (√(n : ℝ))⁻¹ := inv_pos.2 (sqrt_pos.2 n0)
  refine ⟨n, fun _ => (√(n : ℝ))⁻¹, ?_, fun _ => ?_, fun x hx => ?_⟩
  · simp only [inv_pow, sq_sqrt n0.le, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_inv_cancel₀ n0.ne'
  · rw [abs_of_pos r0]
    refine inv_le_of_inv_le₀ hδ (le_sqrt_of_sq_le ?_)
    rw [inv_pow, ← one_div]; exact hkn
  · obtain ⟨l, h1, h2⟩ := lin_int' (fun _ : Fin n => (1 : ℤ)) x
    have e : lin (fun _ => (√(n : ℝ))⁻¹) x = (√(n : ℝ))⁻¹ * lin (fun _ : Fin n => ((1 : ℤ) : ℝ)) x := by
      rw [← lin_smul]; congr 1; funext i; simp
    rw [e, h1] at hx
    have h3 : l = 0 := by exact_mod_cast (mul_eq_zero.1 hx).resolve_left r0.ne'
    rw [h3] at h2
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, Int.zero_emod] at h2
    omega

end Halfspace
