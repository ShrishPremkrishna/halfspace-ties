import Half.XMain

/-! # Finite inputs to the regular halfspace estimate at cutoff 1/3000 -/

namespace Halfspace.Z

open Real Finset X
noncomputable section
variable {n : ℕ}

def twos (k : Fin n → ℤ) : Finset (Fin n) := univ.filter fun i => k i = 2
def odds (k : Fin n → ℤ) : Finset (Fin n) := univ.filter fun i => k i % 2 = 1

structure Base (k : Fin n → ℤ) (p : Fin 2) (d : ℝ) : Prop where
  nn : ∀ i, 0 ≤ k i
  par : (∑ i, k i) % 2 = ((p : ℕ) : ℤ)
  pos : 0 < N k
  small : z k ≤ 0.00034
  bound : ∀ i, z k * kr k i ≤ d
  attained : ∃ i, z k * kr k i = d
  d_le : d ≤ 0.035
  fourth : theta k ≤ 12
  gap : ∀ u ∈ Set.Icc (0 : ℝ) (π / 2), (∃ i, 1 ≤ u * kr k i) → 9.5 ≤ D (kr k) u

structure Inner (k : Fin n → ℤ) (p : Fin 2) (d : ℝ) : Prop extends Base k p d where
  tiny : d ≤ 0.026
  flat : theta k ≤ 3.6
  ordinary : ∃ j, ∀ i, i ≠ j → z k * kr k i ≤ 0.0007

structure Double (k : Fin n → ℤ) (d : ℝ) : Prop where
  nn : ∀ i, 0 ≤ k i
  par : (∑ i, k i) % 2 = 0
  pos : 0 < N k
  small : z k ≤ 0.00017
  bound : ∀ i, z k * kr k i ≤ d
  attained : ∃ i, z k * kr k i = d
  d_le : d ≤ 0.026
  lower : 3.999 ≤ theta k
  fourth : theta k ≤ 14.4
  many : 0.035 * N k ≤ (twos k).card
  odd : 4 ≤ (odds k).card
  ordinary : ∃ j, ∀ i, i ≠ j → z k * kr k i ≤ 0.0007

structure Facts (k : Fin n → ℤ) (p : Fin 2) (d : ℝ) : Prop where
  first : N k + theta k / 12 - ep p - 0.0001 ≤ Ex (fun x => |lin (kr k) x|) / P k
  corr : ∀ v : Fin n → ℝ, dot v v = 1 → dot (kr k) v = 0 →
    |Ex (fun x => Real.sign (lin (kr k) x) * lin v x) / P k| ≤ 0.36 * d * √(theta k) + 0.0002
  mass : p = 0 → 0.9999 ≤ E k 0 (fun _ => 1)
  tie : p = 0 → ∀ v : Fin n → ℝ, dot v v = 1 → dot (kr k) v = 0 →
    0.50 ≤ E k 0 (fun x => |lin v x|)

structure DoubleFacts (k : Fin n → ℤ) : Prop where
  first : N k - 0.002 ≤ Ex (fun x => |lin (kr k) x|) / P k
  corr : ∀ v : Fin n → ℝ, dot v v = 1 → dot (kr k) v = 0 →
    |Ex (fun x => Real.sign (lin (kr k) x) * lin v x) / P k| ≤ 0.040
  mass : 0.99 ≤ E k 0 (fun _ => 1)
  tie : ∀ v : Fin n → ℝ, dot v v = 1 → dot (kr k) v = 0 →
    0.34 ≤ E k 0 (fun x => |lin v x|)

def Win (k : Fin n → ℤ) (R : ℝ) : Prop :=
  ∀ b : Fin n → ℝ, dot (kr k) b = 0 → √(dot b b) ≤ R → (∀ x, lin (kr k + b) x ≠ 0) →
    0.00001 ≤ N k * (W (kr k + b) / k0 ^ 2 - 1)

def Local : Prop :=
  (∀ {m : ℕ} (k : Fin m → ℤ) d, Inner k 0 d → Win k 0.821) ∧
  (∀ {m : ℕ} (k : Fin m → ℤ) d, Inner k 1 d → Win k 0.301) ∧
  (∀ {m : ℕ} (k : Fin m → ℤ) d, Base k 0 d → 3.1 ≤ theta k → Win k 0.411) ∧
  (∀ {m : ℕ} (k : Fin m → ℤ) d, Double k d → Win k 0.581)

def Goal : Prop :=
  ∀ (m : ℕ) (a : Fin m → ℝ), ∑ i, a i ^ 2 = 1 →
    (∀ i, |a i| ≤ 0.074) → (∑ i, a i ^ 4 ≤ 0.000031) →
    (∃ j, ∀ i, i ≠ j → |a i| ≤ 1 / 3000) → (∀ x, lin a x ≠ 0) →
    2 / π + 1 / 10 ^ 7 * ∑ i, a i ^ 4 ≤ W a

end
end Halfspace.Z
