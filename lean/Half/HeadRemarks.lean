import Half.Defs

/-! # The hypotheses of `large_coefficients` can be met for every `δ`, with any number of coefficients equal to `2 σ` -/

namespace Halfspace

open Real Finset

/-- `k` coefficients equal to `2`, many small equal ones of total norm `1`, and any threshold up to `2`. -/
theorem exists_large {δ : ℝ} (hδ : 0 < δ) (k : ℕ) {s : ℝ} (hs : |s| ≤ 2) :
    ∃ (n : ℕ) (a : Fin n → ℝ) (σ : ℝ) (T : Finset (Option (Fin n))), 0 < σ ∧
      let v : Option (Fin n) → ℝ := fun i => i.elim (-s) a
      ∑ i ∈ T, v i ^ 2 = σ ^ 2 ∧ (∀ i ∈ T, |v i| ≤ δ * σ) ∧ (∀ i ∉ T, |v i| ≤ 2 * σ) ∧ k ≤ #{i | a i = 2 * σ} := by
  obtain ⟨m, hm⟩ := exists_nat_ge (1 / δ ^ 2)
  have m0 : (0 : ℝ) < m := lt_of_lt_of_le (by positivity) hm
  have r0 : 0 < (√(m : ℝ))⁻¹ := inv_pos.2 (sqrt_pos.2 m0)
  refine ⟨k + m, Fin.append (fun _ => 2) fun _ => (√(m : ℝ))⁻¹, 1, univ.map ((Fin.natAddEmb k).trans Function.Embedding.some),
    one_pos, ?_, ?_, ?_, ?_⟩
  · simp only [sum_map, Function.Embedding.trans_apply, Fin.natAddEmb_apply, Function.Embedding.some_apply, Option.elim,
      Fin.append_right, inv_pow, sq_sqrt m0.le, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [mul_inv_cancel₀ m0.ne', one_pow]
  · intro i hi
    obtain ⟨j, -, rfl⟩ := mem_map.1 hi
    simp only [Function.Embedding.trans_apply, Fin.natAddEmb_apply, Function.Embedding.some_apply, Option.elim, Fin.append_right]
    rw [abs_of_pos r0, mul_one]
    refine inv_le_of_inv_le₀ hδ (le_sqrt_of_sq_le ?_)
    rw [inv_pow, ← one_div]; exact hm
  · intro i hi
    rcases i with - | i
    · simpa  using hs
    · refine Fin.addCases (fun j => ?_) (fun j hj => ?_) i hi
      · intro _; simp 
      · exact absurd (mem_map.2 ⟨j, mem_univ _, rfl⟩) hj
  · calc k = #(univ.map (Fin.castAddEmb m : Fin k ↪ Fin (k + m))) := by simp
      _ ≤ _ := card_le_card fun i hi => by
        obtain ⟨j, -, rfl⟩ := mem_map.1 hi
        simp

end Halfspace
