import Half.YcSort
import Half.YbSame

/-! # The strict slice bound at six, eight and ten -/

namespace Halfspace.Y
open Real

lemma SmallCase.bound {n M A H R : ℕ} {e L : ℝ} (c : SmallCase n M A H R e L) :
    SliceBound n := by
  obtain ⟨hn,he⟩ := c.size
  apply normalized_bound he
  intro q a b ha hv hf
  by_contra! hw
  apply c.impossible ha hv hf hw
  intro i j hij
  exact c.same_trial.lt (c.scalar hw).1 (same_pair hn he ha hv hf i j hij)

theorem slice_small {n : ℕ} (hn : n = 6 ∨ n = 8 ∨ n = 10) : SliceBound n := by
  have h : ∃ M A H R e L, SmallCase n M A H R e L := by
    rcases hn with rfl | rfl | rfl
    · exact ⟨_, _, _, _, _, _, SmallCase.six⟩
    · exact ⟨_, _, _, _, _, _, SmallCase.eight⟩
    · exact ⟨_, _, _, _, _, _, SmallCase.ten⟩
  obtain ⟨_, _, _, _, _, _, c⟩ := h
  exact c.bound

end Halfspace.Y
