import Half.ZaAssembly
import Half.ZaThreshold
import Half.ZbFacts
import Half.ZcClose

/-! # Regular halfspaces with cutoff 1/3000 -/

namespace Halfspace

open Real Finset

theorem Z.homogeneous : Z.Goal := Z.locate (Z.close Z.baseFacts Z.doubleFacts)

theorem regular_halfspaces_3000 (n : ℕ) (a : Fin n → ℝ) (ha : ∑ i, a i ^ 2 = 1)
    (hd : ∀ i, |a i| ≤ 1 / 3000) (ht : ∀ x, lin a x ≠ 0) :
    2 / π + 1 / 10 ^ 7 * ∑ i, a i ^ 4 ≤ W a := by
  exact Z.homogeneous_small Z.homogeneous n a ha hd ht

theorem regular_halfspaces_threshold_3000 (n : ℕ) (a : Fin n → ℝ) (s b : ℝ)
    (hb : b = 1 ∨ b = -1) (ha : ∑ i, a i ^ 2 = 1) (hd : ∀ i, |a i| ≤ 1 / 3000) :
    let f : Cube n → ℝ := fun x => if lin a x = s then b else Real.sign (lin a x - s)
    2 / π ≤ (Ex f) ^ 2 + ∑ i, (Ex fun x => f x * sg (x i)) ^ 2 := by
  exact Z.threshold Z.homogeneous n a s b hb ha hd

end Halfspace
