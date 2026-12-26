import Half.YaGlue
import Half.YaRadius
import Half.YdRound

/-! # Halfspaces agreeing with a majority at every strict majority -/

namespace Halfspace

open Real Finset

theorem flat_threshold {m : ℕ} (a : Fin m → ℝ) (s b : ℝ)
    (k : Option (Fin m) → ℝ)
    (hb : b = 1 ∨ b = -1)
    (hk : ∀ i, k i = 0 ∨ k i = 1 ∨ k i = -1)
    (hne : ∃ i, k i ≠ 0)
    (agree : ∀ x : Cube m,
      let K := k none + lin (fun i => k (some i)) x
      let f := if lin a x = s then b else Real.sign (lin a x - s)
      K ≠ 0 → f = Real.sign K) :
    let f : Cube m → ℝ :=
      fun x => if lin a x = s then b else Real.sign (lin a x - s)
    2 / π < (Ex f)^2 + ∑ i, (Ex fun x => f x * sg (x i))^2 := by
  exact Y.affine (Y.all_slices (fun _ => Y.phase_round)) a s b k hb hk hne agree

/-- A sufficient condition for agreement. The optional constant is included among
the n signed terms of the reference form. -/
theorem flat_radius {m n : ℕ} (k : Option (Fin m) → ℝ) (c : Fin m → ℝ) (t b r : ℝ)
    (hb : b = 1 ∨ b = -1) (hk : ∀ i, k i = 0 ∨ k i = 1 ∨ k i = -1)
    (hne : ∃ i, k i ≠ 0) (hn : ∑ i, |k i| = n) (hr : 0 < r)
    (hs : |t| + ∑ i, |c i| < r * (if Even n then 2 else 1)) :
    let a := r • (fun i => k (some i)) + c
    let s := t - r * k none
    let f : Cube m → ℝ := fun x => if lin a x = s then b else Real.sign (lin a x - s)
    2 / π < (Ex f)^2 + ∑ i, (Ex fun x => f x * sg (x i))^2 := by
  exact flat_threshold _ _ _ k hb hk hne (Y.radius_agree k c t b r hk hn hr hs)

/-- The first two bits decide whenever they agree. A third bit breaks their ties. -/
theorem flat_example :
    ∃ (a : Fin 3 → ℝ) (s b : ℝ) (k : Option (Fin 3) → ℝ),
      (b = 1 ∨ b = -1) ∧ (∀ i, k i = 0 ∨ k i = 1 ∨ k i = -1) ∧ (∃ i, k i ≠ 0) ∧
      (∀ x : Cube 3,
        let K := k none + lin (fun i => k (some i)) x
        let f := if lin a x = s then b else Real.sign (lin a x - s)
        K ≠ 0 → f = Real.sign K) := by
  refine ⟨![1, 1, 1/2], 0, 1, fun i => i.elim 0 ![1, 1, 0], Or.inl rfl, ?_, ⟨some 0, by simp⟩, ?_⟩
  · rintro (_ | i)
    · exact Or.inl rfl
    · fin_cases i <;> simp
  · intro x
    cases h0 : x 0 <;> cases h1 : x 1 <;> cases h2 : x 2 <;>
      norm_num [lin, Fin.sum_univ_succ, sg, h0, h1, h2, Real.sign]

end Halfspace
