import Half.XaAssembly
import Half.XaFirst
import Half.XaSign
import Half.XaCentral
import Half.XaEarly

/-! # Regular halfspaces with an explicit cutoff -/

namespace Halfspace

open Real Finset

theorem X.explicit_homogeneous : X.Homogeneous :=
  X.homogeneous X.early (fun _ _ _ h => ⟨X.first h, X.corr h⟩) (fun _ _ h => X.central h)

theorem regular_halfspaces_explicit (n : ℕ) (a : Fin n → ℝ) (ha : ∑ i, a i ^ 2 = 1)
    (hd : ∀ i, |a i| ≤ 1 / 10 ^ 9) (ht : ∀ x, lin a x ≠ 0) :
    2 / π + 1 / 10 ^ 7 * ∑ i, a i ^ 4 ≤ W a := by
  exact X.homogeneous_small X.explicit_homogeneous n a ha hd ht

theorem regular_halfspaces_threshold_explicit (n : ℕ) (a : Fin n → ℝ) (s b : ℝ)
    (hb : b = 1 ∨ b = -1) (ha : ∑ i, a i ^ 2 = 1) (hd : ∀ i, |a i| ≤ 1 / 10 ^ 9) :
    let f : Cube n → ℝ := fun x => if lin a x = s then b else Real.sign (lin a x - s)
    2 / π ≤ (Ex f) ^ 2 + ∑ i, (Ex fun x => f x * sg (x i)) ^ 2 := by
  exact X.threshold X.explicit_homogeneous n a s b hb ha hd

end Halfspace
