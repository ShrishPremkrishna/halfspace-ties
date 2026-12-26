import Mathlib

/-!
The definitions and the theorems, written with mathlib alone; nothing of `Half/` is imported. For an independent kernel (`con-leche --compare`, see
`second-kernel.sh`): it accepts the proof only if it proves exactly these statements about exactly these definitions. This file is not part of the proof.
-/

namespace Halfspace

open Real

abbrev Cube (n : ℕ) := Fin n → Bool

def sg (b : Bool) : ℝ := if b then 1 else -1

def lin {n : ℕ} (a : Fin n → ℝ) (x : Cube n) : ℝ := ∑ i, a i * sg (x i)

noncomputable def Ex {n : ℕ} (F : Cube n → ℝ) : ℝ := (∑ x, F x) / 2 ^ n

noncomputable def W {n : ℕ} (a : Fin n → ℝ) : ℝ := ∑ i, (Ex fun x => Real.sign (lin a x) * sg (x i)) ^ 2

theorem large_coefficients : ∃ δ > 0, ∀ (n : ℕ) (a : Fin n → ℝ) (s b σ : ℝ) (T : Finset (Option (Fin n))), b = 1 ∨ b = -1 → 0 < σ →
    let v : Option (Fin n) → ℝ := fun i => i.elim (-s) a
    ∑ i ∈ T, v i ^ 2 = σ ^ 2 → (∀ i ∈ T, |v i| ≤ δ * σ) → (∀ i ∉ T, |v i| ≤ 2 * σ) →
    let f : Cube n → ℝ := fun x => if lin a x = s then b else Real.sign (lin a x - s)
    2 / π ≤ (Ex f) ^ 2 + ∑ i, (Ex fun x => f x * sg (x i)) ^ 2 := sorry

theorem exists_large {δ : ℝ} (hδ : 0 < δ) (k : ℕ) {s : ℝ} (hs : |s| ≤ 2) :
    ∃ (n : ℕ) (a : Fin n → ℝ) (σ : ℝ) (T : Finset (Option (Fin n))), 0 < σ ∧
      let v : Option (Fin n) → ℝ := fun i => i.elim (-s) a
      ∑ i ∈ T, v i ^ 2 = σ ^ 2 ∧ (∀ i ∈ T, |v i| ≤ δ * σ) ∧ (∀ i ∉ T, |v i| ≤ 2 * σ) ∧ k ≤ Finset.card {i | a i = 2 * σ} := sorry

theorem large_coefficients_explicit (n : ℕ) (a : Fin n → ℝ) (s b σ : ℝ)
    (T : Finset (Option (Fin n))) (hb : b = 1 ∨ b = -1) (hσ : 0 < σ) :
    let v : Option (Fin n) → ℝ := fun i => i.elim (-s) a
    ∑ i ∈ T, v i ^ 2 = σ ^ 2 → (∀ i ∈ T, |v i| ≤ 1 / 10 ^ 21 * σ) → (∀ i ∉ T, |v i| ≤ 2 * σ) →
    let f : Cube n → ℝ := fun x => if lin a x = s then b else Real.sign (lin a x - s)
    2 / π ≤ (Ex f) ^ 2 + ∑ i, (Ex fun x => f x * sg (x i)) ^ 2 := sorry

theorem exists_large_explicit (k : ℕ) {s : ℝ} (hs : |s| ≤ 2) :
    ∃ (n : ℕ) (a : Fin n → ℝ) (σ : ℝ) (T : Finset (Option (Fin n))), 0 < σ ∧
      let v : Option (Fin n) → ℝ := fun i => i.elim (-s) a
      ∑ i ∈ T, v i ^ 2 = σ ^ 2 ∧ (∀ i ∈ T, |v i| ≤ 1 / 10 ^ 21 * σ) ∧
        (∀ i ∉ T, |v i| ≤ 2 * σ) ∧ k ≤ Finset.card {i | a i = 2 * σ} := sorry

theorem large_coefficients_3000 (n : ℕ) (a : Fin n → ℝ) (s b σ : ℝ)
    (T : Finset (Option (Fin n))) (hb : b = 1 ∨ b = -1) (hσ : 0 < σ) :
    let v : Option (Fin n) → ℝ := fun i => i.elim (-s) a
    ∑ i ∈ T, v i ^ 2 = σ ^ 2 → (∀ i ∈ T, |v i| ≤ 1 / 45000000 * σ) → (∀ i ∉ T, |v i| ≤ 2 * σ) →
    let f : Cube n → ℝ := fun x => if lin a x = s then b else Real.sign (lin a x - s)
    2 / π ≤ (Ex f) ^ 2 + ∑ i, (Ex fun x => f x * sg (x i)) ^ 2 := sorry

theorem exists_large_3000 (k : ℕ) {s : ℝ} (hs : |s| ≤ 2) :
    ∃ (n : ℕ) (a : Fin n → ℝ) (σ : ℝ) (T : Finset (Option (Fin n))), 0 < σ ∧
      let v : Option (Fin n) → ℝ := fun i => i.elim (-s) a
      ∑ i ∈ T, v i ^ 2 = σ ^ 2 ∧ (∀ i ∈ T, |v i| ≤ 1 / 45000000 * σ) ∧
        (∀ i ∉ T, |v i| ≤ 2 * σ) ∧ k ≤ Finset.card {i | a i = 2 * σ} := sorry

theorem regular_halfspaces : ∃ δ > 0, ∃ c > 0, ∀ (n : ℕ) (a : Fin n → ℝ), ∑ i, a i ^ 2 = 1 →
    (∀ i, |a i| ≤ δ) → (∀ x, lin a x ≠ 0) → 2 / π + c * ∑ i, a i ^ 4 ≤ W a := sorry

theorem regular_halfspaces_threshold : ∃ δ > 0, ∀ (n : ℕ) (a : Fin n → ℝ) (s b : ℝ), b = 1 ∨ b = -1 →
    ∑ i, a i ^ 2 = 1 → (∀ i, |a i| ≤ δ) →
    let f : Cube n → ℝ := fun x => if lin a x = s then b else Real.sign (lin a x - s)
    2 / π ≤ (Ex f) ^ 2 + ∑ i, (Ex fun x => f x * sg (x i)) ^ 2 := sorry

theorem exists_regular {δ : ℝ} (hδ : 0 < δ) : ∃ (n : ℕ) (a : Fin n → ℝ), ∑ i, a i ^ 2 = 1 ∧ (∀ i, |a i| ≤ δ) ∧ ∀ x, lin a x ≠ 0 := sorry

theorem regular_halfspaces_explicit (n : ℕ) (a : Fin n → ℝ) (ha : ∑ i, a i ^ 2 = 1)
    (hd : ∀ i, |a i| ≤ 1 / 10 ^ 9) (ht : ∀ x, lin a x ≠ 0) :
    2 / π + 1 / 10 ^ 7 * ∑ i, a i ^ 4 ≤ W a := sorry

theorem regular_halfspaces_threshold_explicit (n : ℕ) (a : Fin n → ℝ) (s b : ℝ)
    (hb : b = 1 ∨ b = -1) (ha : ∑ i, a i ^ 2 = 1) (hd : ∀ i, |a i| ≤ 1 / 10 ^ 9) :
    let f : Cube n → ℝ := fun x => if lin a x = s then b else Real.sign (lin a x - s)
    2 / π ≤ (Ex f) ^ 2 + ∑ i, (Ex fun x => f x * sg (x i)) ^ 2 := sorry

theorem regular_halfspaces_3000 (n : ℕ) (a : Fin n → ℝ) (ha : ∑ i, a i ^ 2 = 1)
    (hd : ∀ i, |a i| ≤ 1 / 3000) (ht : ∀ x, lin a x ≠ 0) :
    2 / π + 1 / 10 ^ 7 * ∑ i, a i ^ 4 ≤ W a := sorry

theorem regular_halfspaces_threshold_3000 (n : ℕ) (a : Fin n → ℝ) (s b : ℝ)
    (hb : b = 1 ∨ b = -1) (ha : ∑ i, a i ^ 2 = 1) (hd : ∀ i, |a i| ≤ 1 / 3000) :
    let f : Cube n → ℝ := fun x => if lin a x = s then b else Real.sign (lin a x - s)
    2 / π ≤ (Ex f) ^ 2 + ∑ i, (Ex fun x => f x * sg (x i)) ^ 2 := sorry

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
    2 / π < (Ex f)^2 + ∑ i, (Ex fun x => f x * sg (x i))^2 := sorry

theorem flat_radius {m n : ℕ} (k : Option (Fin m) → ℝ) (c : Fin m → ℝ) (t b r : ℝ)
    (hb : b = 1 ∨ b = -1) (hk : ∀ i, k i = 0 ∨ k i = 1 ∨ k i = -1)
    (hne : ∃ i, k i ≠ 0) (hn : ∑ i, |k i| = n) (hr : 0 < r)
    (hs : |t| + ∑ i, |c i| < r * (if Even n then 2 else 1)) :
    let a := r • (fun i => k (some i)) + c
    let s := t - r * k none
    let f : Cube m → ℝ := fun x => if lin a x = s then b else Real.sign (lin a x - s)
    2 / π < (Ex f)^2 + ∑ i, (Ex fun x => f x * sg (x i))^2 := sorry

theorem flat_example :
    ∃ (a : Fin 3 → ℝ) (s b : ℝ) (k : Option (Fin 3) → ℝ),
      (b = 1 ∨ b = -1) ∧ (∀ i, k i = 0 ∨ k i = 1 ∨ k i = -1) ∧ (∃ i, k i ≠ 0) ∧
      (∀ x : Cube 3,
        let K := k none + lin (fun i => k (some i)) x
        let f := if lin a x = s then b else Real.sign (lin a x - s)
        K ≠ 0 → f = Real.sign K) := sorry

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
      2 / π ≤ (Ex f) ^ 2 + ∑ i, (Ex fun x => f x * sg (x i)) ^ 2) := sorry

open Filter Topology

noncomputable def tieProb (n : ℕ) : ℝ := (n.choose (n / 2) : ℝ) / ((2 ^ n : ℕ) : ℝ)

theorem majority_on_ties (n q : ℕ) (hn : Even n) (hn' : 2 ≤ n) (hq : Odd q) :
    let a : Fin (n + q) → ℝ := Fin.append (fun _ : Fin n => 1)
      (fun _ : Fin q => 1 / ((q : ℝ) + 1))
    (∀ x, lin a x ≠ 0) ∧ W a = tieProb n ^ 2 * (n + q * tieProb (q - 1) ^ 2) := sorry

theorem majority_on_ties_limit (n : ℕ) :
    Tendsto (fun j : ℕ => tieProb n ^ 2 * ((n : ℝ) + ((2*j+1 : ℕ) : ℝ) * tieProb (2*j) ^ 2))
      atTop (𝓝 (tieProb n ^ 2 * (n + 2 / π))) := sorry

theorem majority_on_ties_excess :
    Tendsto (fun j : ℕ => ((2*j : ℕ) : ℝ) *
      (tieProb (2*j) ^ 2 * (((2*j : ℕ) : ℝ) + 2 / π) - 2 / π))
      atTop (𝓝 (2 / π * (2 / π - 1 / 2))) := sorry

theorem uncovered_seven :
    let a : Fin 7 → ℝ := ![4,3,2,2,2,1,1]
    (∀ x, lin a x ≠ 0) ∧ ∀ k : Option (Fin 7) → ℝ,
      (∀ i, k i = 0 ∨ k i = 1 ∨ k i = -1) → (∃ i, k i ≠ 0) →
      ∃ x : Cube 7, let K := k none + lin (fun i => k (some i)) x
                    K ≠ 0 ∧ Real.sign (lin a x) ≠ Real.sign K := sorry

theorem homogeneous_mean_zero (n : ℕ) (a : Fin n → ℝ) :
    Ex (fun x => Real.sign (lin a x)) = 0 := sorry

theorem odd_majority_weight (j : ℕ) :
    let a : Fin (2*j+1) → ℝ := fun _ => 1
    (∀ x, lin a x ≠ 0) ∧ W a = ((2*j+1 : ℕ) : ℝ) * tieProb (2*j) ^ 2 := sorry

theorem odd_majority_limit :
    Tendsto (fun j : ℕ => W (fun _ : Fin (2*j+1) => (1:ℝ))) atTop (𝓝 (2/π)) := sorry

theorem even_majority_weight (n : ℕ) (hn : Even n) (h2 : 2 ≤ n) :
    W (fun _ : Fin n => (1:ℝ)) = n * tieProb n ^ 2 ∧ n * tieProb n ^ 2 < 2/π := sorry

theorem even_majority_deficit :
    Tendsto (fun j : ℕ => ((2*j : ℕ) : ℝ) *
      (2 / π - ((2*j : ℕ) : ℝ) * tieProb (2*j) ^ 2)) atTop (𝓝 (1 / π)) := sorry

theorem odd_majority_decreasing :
    StrictAnti (fun j : ℕ => ((2*j+1 : ℕ) : ℝ) * tieProb (2*j) ^ 2) := sorry

theorem tie_gap_bounds (n : ℕ) (hn : Even n) (h2 : 2 ≤ n) :
    1 / 2 < 2 / (π * tieProb n ^ 2) - n ∧ 2 / (π * tieProb n ^ 2) - n < 0.55 := sorry

theorem tie_gap_limit :
    Tendsto (fun j : ℕ => 2 / (π * tieProb (2*j) ^ 2) - ((2*j : ℕ) : ℝ))
      atTop (𝓝 (1 / 2)) := sorry

theorem slice_deficit (n : ℕ) (hn : Even n) (h2 : 2 ≤ n) (w : ℝ)
    (hw : (1 - 1 / ((n : ℝ) - 1) ^ 2) / 2 ≤ w) :
    2 / π - 1 / (n : ℝ) ^ 2 ≤ tieProb n ^ 2 * (n + w) := sorry

theorem regular_dimension (n : ℕ) (a : Fin n → ℝ) (ha : ∑ i, a i ^ 2 = 1)
    (hd : ∀ i, |a i| ≤ 1 / 3000) : 9000000 ≤ n := sorry

theorem large_dimension (n : ℕ) (v : Option (Fin n) → ℝ) (σ : ℝ)
    (T : Finset (Option (Fin n))) (hσ : 0 < σ) (hT : ∑ i ∈ T, v i ^ 2 = σ ^ 2)
    (hd : ∀ i ∈ T, |v i| ≤ 1 / 45000000 * σ) : 45000000 ^ 2 ≤ n + 1 := sorry

theorem unspecified_dimension (c : ℝ) (hc : 0 < c) :
    ∃ N : ℕ, (∀ n : ℕ, n ≤ N → ∀ a : Fin n → ℝ, ∑ i, a i ^ 2 = 1 →
      (∀ x, lin a x ≠ 0) → 2 / π + c * ∑ i, a i ^ 4 ≤ W a) →
    (∀ (n : ℕ) (a : Fin n → ℝ), ∑ i, a i ^ 2 = 1 → (∀ x, lin a x ≠ 0) →
      2 / π + min (c / 2) (1 / 10 ^ 7) * ∑ i, a i ^ 4 ≤ W a) ∧
    (∀ (n : ℕ) (a : Fin n → ℝ) (s b : ℝ), b = 1 ∨ b = -1 →
      let f : Cube n → ℝ := fun x => if lin a x = s then b else Real.sign (lin a x - s)
      2 / π ≤ (Ex f) ^ 2 + ∑ i, (Ex fun x => f x * sg (x i)) ^ 2) := sorry

theorem seven_weight :
    W ![4,3,2,2,2,1,1] = 173 / 256 ∧ 2 / π < W ![4,3,2,2,2,1,1] := sorry

end Halfspace
