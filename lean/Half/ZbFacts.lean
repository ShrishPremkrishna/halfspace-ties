import Half.ZbSlice
import Half.ZbSign

/-! # Folded Fourier estimates for the regular cutoff -/

namespace Halfspace.Z
open Real Finset X
variable {n : ℕ}

theorem baseFacts (k : Fin n → ℤ) (p : Fin 2) (d : ℝ) (h : Base k p d) : Facts k p d := by
  refine ⟨?_, fun v hv hk => ?_, ?_, ?_⟩
  · simpa using h.band.first (Or.inl rfl)
  · simpa using h.band.corr (Or.inl rfl) v hv hk
  · rintro rfl
    simpa using h.band.mass (Or.inl rfl)
  · rintro rfl v hv hk
    simpa using h.band.tie (Or.inl rfl) v hv hk

theorem doubleFacts (k : Fin n → ℤ) (d : ℝ) (h : Double k d) : DoubleFacts k := by
  refine ⟨?_, fun v hv hk => ?_, ?_, fun v hv hk => ?_⟩
  · have hh := h.band.first (Or.inr ⟨rfl, rfl⟩)
    simp only [ep, ite_true] at hh
    linarith [h.lower]
  · have ht : √(theta k) ≤ 3.8 := by rw [sqrt_le_left (by norm_num)]; linarith [h.fourth]
    have hd := mul_le_mul h.d_le ht (sqrt_nonneg _) (by norm_num)
    linarith [h.band.corr (Or.inr rfl) v hv hk]
  · linarith [h.band.mass (Or.inr rfl)]
  · linarith [h.band.tie (Or.inr rfl) v hv hk]

end Halfspace.Z
