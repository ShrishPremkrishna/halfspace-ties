import Half.Examples

/-! # The balanced slice times a free cube -/

namespace Halfspace.Y
open Real Finset
noncomputable section

/-- The strings with exactly n/2 true entries. -/
abbrev Slice (n : ℕ) := {x : Cube n // (univ.filter fun i => x i = true).card = n / 2}

variable {n q : ℕ}

/-- The uniform mean on the slice and the independent free cube. -/
def E (f : Slice n → Cube q → ℝ) : ℝ := (∑ x, Ex (f x)) / Fintype.card (Slice n)

def form (a : Fin n → ℝ) (b : Fin q → ℝ) (x : Slice n) (y : Cube q) : ℝ :=
  lin a x.val + lin b y

def chiX (f : Slice n → Cube q → ℝ) (i : Fin n) : ℝ :=
  E fun x y => f x y * sg (x.val i)

def chiY (f : Slice n → Cube q → ℝ) (j : Fin q) : ℝ :=
  E fun x y => f x y * sg (y j)

def weight (f : Slice n → Cube q → ℝ) : ℝ :=
  dot (chiX f) (chiX f) + dot (chiY f) (chiY f)

def pn (n : ℕ) : ℝ := (n.choose (n / 2) : ℝ) / 2 ^ n

def SliceBound (n : ℕ) : Prop :=
  ∀ (q : ℕ) (a : Fin n → ℝ) (b : Fin q → ℝ), (∀ x y, form a b x y ≠ 0) →
    2 / π < pn n ^ 2 * (n + weight (fun x y => Real.sign (form a b x y)))

end
end Halfspace.Y
