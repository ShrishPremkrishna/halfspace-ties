import Half.Defs

/-! # Finite lattice profiles and the estimates used at an early resonance -/

namespace Halfspace.X

open Real Finset
noncomputable section
variable {n : ℕ}

def kr (k : Fin n → ℤ) : Fin n → ℝ := fun i => (k i : ℝ)
def N (k : Fin n → ℤ) : ℝ := ∑ i, kr k i ^ 2
def z (k : Fin n → ℤ) : ℝ := 1 / √(N k)
def P (k : Fin n → ℤ) : ℝ := k0 * z k
def theta (k : Fin n → ℤ) : ℝ := (∑ i, kr k i ^ 4) / N k
def ones (k : Fin n → ℤ) : Finset (Fin n) := univ.filter fun i => k i = 1
def ep (p : Fin 2) : ℝ := if p = 0 then 1 / 3 else -(1 / 6)
def eps (k : Fin n → ℤ) : ℝ := if theta k ≤ 1.04 then 11 / 10 ^ 6 else 6 / 10 ^ 5

structure Profile (k : Fin n → ℤ) (p : Fin 2) (d : ℝ) : Prop where
  nn : ∀ i, 0 ≤ k i
  par : (∑ i, k i) % 2 = ((p : ℕ) : ℤ)
  pos : 0 < N k
  small : z k ≤ 2 / 10 ^ 8
  bound : ∀ i, z k * kr k i ≤ d
  d_le : d ≤ 0.00014
  fourth : theta k ≤ 10
  gap : ∀ u ∈ Set.Icc (0 : ℝ) (π / 2), (∃ i, 1 ≤ u * kr k i) → 9.5 ≤ D (kr k) u

structure Early (k : Fin n → ℤ) (p : Fin 2) (d : ℝ) (w : Fin n → ℝ)
    : Prop extends Profile k p d where
  attained : ∃ i, z k * kr k i = d
  flat : theta k ≤ 3.5
  many : N k / 6 ≤ (ones k).card
  tiny : z k ≤ 1.01 / 10 ^ 9
  ordinary : ∃ j, ∀ i, i ≠ j → z k * kr k i ≤ 1.51 / 10 ^ 9
  orth : dot (kr k) w = -dot w w
  size : √(dot w w) ≤ 3.2
  rounded : ∀ i, |w i| ≤ 1 / 2
  positive : ∀ i, 0 ≤ kr k i + w i
  free : ∀ x, lin (kr k + w) x ≠ 0
  nonzero : p = 0 → dot w w ≠ 0

/-- C1 and C2, including the version without a restriction on the inner product. -/
structure Estimates (k : Fin n → ℤ) (p : Fin 2) (d : ℝ) : Prop where
  first : N k + theta k / 12 - ep p - 1 / 10 ^ 7 ≤ Ex (fun x => |lin (kr k) x|) / P k
  corr : ∀ v : Fin n → ℝ, dot v v = 1 →
    |Ex (fun x => Real.sign (lin (kr k) x) * lin v x) / P k - dot (kr k) v| ≤
      2 * d * √(theta k) + 1 / 10 ^ 7 + (if |dot (kr k) v| ≤ 4 then 0 else 8 * z k)

/-- F1 after applying the pointwise absolute value inequality. -/
def Hinge (k : Fin n → ℤ) (p : Fin 2) (d : ℝ) (w : Fin n → ℝ) : Prop :=
  Ex (fun x => H p (lin w x)) - √(dot w w) * (1.26 * d + eps k) ≤
    Ex (fun x => |lin (kr k + w) x| - |lin (kr k) x| - Real.sign (lin (kr k) x) * lin w x) / P k

/-- G1. -/
def Excess (k : Fin n → ℤ) (p : Fin 2) (d : ℝ) (w : Fin n → ℝ) : Prop :=
  (theta k - 1) / 6 + Delta p w -
    2 * (√(dot w w) + 1) * (1.26 * d + eps k + 2 * d * √(theta k) + 1 / 10 ^ 7) -
    2 / 10 ^ 7 ≤ N k * (W (kr k + w) / k0 ^ 2 - 1)

/-- D–I supply this statement. The two analytic inputs are C1–2 and G1. -/
def EarlyClaim (n : ℕ) : Prop :=
  (∀ (k : Fin n → ℤ) p d, Profile k p d → Estimates k p d) →
  ∀ (k : Fin n → ℤ) p d w, Early k p d w → (Hinge k p d w → Excess k p d w) →
    0.00001 ≤ N k * (W (kr k + w) / k0 ^ 2 - 1)

end
end Halfspace.X
