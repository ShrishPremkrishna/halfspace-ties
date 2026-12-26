import Half.YaLength
import Half.YbClose

/-! # Closing the large slice estimate after rounding the phase -/

namespace Halfspace.Y
open Real Finset

def PhaseRound (n : ℕ) : Prop :=
  ∀ {q : ℕ} {a : Fin n → ℝ} {b : Fin q → ℝ}, 12 ≤ n → Even n → (∑ i, a i) = 0 →
    dot a a + dot b b = 1 → pn n ^ 2 * (n + weight (fun x y => Real.sign (form a b x y))) ≤ 2 / π →
    let d := scale n (dot a a)
    ∃ (l : Fin n → ℤ) (k : Fin q → ℤ),
      let u := fun i => a i / d - ((l i : ℝ) - (∑ j, (l j : ℝ)) / n) / 2
      let v := fun i => b i / d - (k i : ℝ) / 2
      dot u u + dot v v < 1 / 16

theorem slice_large {n : ℕ} (phase : PhaseRound n) (hn : 12 ≤ n) (he : Even n) : SliceBound n := by
  apply normalized_bound he
  intro q a b ha hv hf
  by_contra! hw
  obtain ⟨l, k, h⟩ := phase hn he ha hv hw
  obtain ⟨l', heq, hl⟩ := recenter (by omega : 0 < n) l
  let d := scale n (dot a a)
  let u := fun i => a i / d - ((l i : ℝ) - (∑ j, (l j : ℝ)) / n) / 2
  let v := fun i => b i / d - (k i : ℝ) / 2
  have hr : Residue a b d l' k u v := by
    refine ⟨?_, ?_, h⟩
    · rw [heq]
      funext i
      simp only [u, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, centerZ]
      ring
    · funext j
      simp only [v, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, liftZ]
      ring
  have hd : 0 < d := scale_pos (by omega) (dot_self_nonneg _)
  have herr := err_mean hd (large_inverse hn he ha hv hw)
  obtain ⟨hp, hs⟩ := residue_small hr hn he ha herr
  have h2 := length_two hr hn he ha hv rfl hl hs hp
  have h3 := projected_close hr hn he ha hv rfl hs
  exact (large_weight hn he hw).not_gt (pair_close hn he ha hv hf l' k h2 (d/2) h3)

end Halfspace.Y
