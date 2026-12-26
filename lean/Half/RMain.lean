import Half.RBound

/-! # Reduction of the halfspace conjecture to bounded dimension -/

namespace Halfspace

open Real Finset

/-- An explicit bit bound for a gain of at least `1/q`. An existential
cutoff would be vacuous, since a counterexample could itself set the cutoff. -/
def dimBound (q : ℕ) : ℕ :=
  let r := 10 ^ 40 * (q + 1)
  16 * r ^ 20 + r ^ 8 + 1

/-- A gain on tie-free homogeneous forms through a finite dimension suffices for
a uniform gain in all dimensions and the affine bound with either tie sign. -/
theorem bounded_dimension_reduction (c : ℝ) (hc : 0 < c) :
    (∀ n : ℕ, n ≤ dimBound ⌈1 / c⌉₊ → ∀ a : Fin n → ℝ, ∑ i, a i ^ 2 = 1 →
      (∀ x, lin a x ≠ 0) → 2 / π + c * ∑ i, a i ^ 4 ≤ W a) →
    (∀ (n : ℕ) (a : Fin n → ℝ), ∑ i, a i ^ 2 = 1 → (∀ x, lin a x ≠ 0) →
      2 / π + min (c / 2) (1 / 10 ^ 7) * ∑ i, a i ^ 4 ≤ W a) ∧
    (∀ (n : ℕ) (a : Fin n → ℝ) (s b : ℝ), b = 1 ∨ b = -1 →
      let f : Cube n → ℝ := fun x => if lin a x = s then b else Real.sign (lin a x - s)
      2 / π ≤ (Ex f) ^ 2 + ∑ i, (Ex fun x => f x * sg (x i)) ^ 2) := by
  intro hg
  have hom := R.homogeneous hc (p := 10 ^ 40 * (⌈1 / c⌉₊ + 1)) rfl hg
  refine ⟨hom, ?_⟩
  intro n a s b hb f
  obtain ⟨t, ht, he⟩ := Y.remove_ties a s b hb
  have h0 : ∀ x, lin (Fin.cons (-t) a) x ≠ 0 := by
    intro x
    rw [Y.prepend]
    cases x 0
    · have hh := ht (neg (Fin.tail x))
      rw [lin_neg] at hh
      simp only [sg, Bool.false_eq_true, ↓reduceIte]
      intro hx; apply hh; linarith
    · have hh := ht (Fin.tail x)
      simp only [sg, ↓reduceIte]
      intro hx; apply hh; linarith
  have hf : f = fun x => Real.sign (lin a x - t) := funext he
  rw [hf, ← W_cons]
  have hw := R.normalize (c := min (c / 2) (1 / 10 ^ 7)) _ h0 (hom (n+1))
  exact le_trans (le_add_of_nonneg_right (by positivity)) hw

end Halfspace
