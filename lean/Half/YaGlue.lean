import Half.YaAffine
import Half.YaLarge
import Half.YaSmall
import Half.YcSmall

/-! # All even positive block sizes -/

namespace Halfspace.Y

theorem all_slices (phase : ∀ n, PhaseRound n) (n : ℕ) (he : Even n) (hn : 0 < n) :
    SliceBound n := by
  obtain ⟨m, hm⟩ := he.two_dvd
  rcases (show n = 2 ∨ n = 4 ∨ (n = 6 ∨ n = 8 ∨ n = 10) ∨ 12 ≤ n by omega) with h | h | h | h
  · rw [h]; exact slice_two
  · rw [h]; exact slice_four
  · exact slice_small h
  · exact slice_large (phase n) h he

end Halfspace.Y
