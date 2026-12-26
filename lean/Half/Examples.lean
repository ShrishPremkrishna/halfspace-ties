import Half.Rounding
import Half.Normal

/-!
# Equality in the inequality for rounding errors, and the weight of majority

For `w = t (± e_i ± e_j)` with `0 < t ≤ 1/2` the excess `Delta 0 w` is `0`.
Majority on `n` coordinates has weight below `2/π` for even `n` (with the value `0` on ties); for odd `n` its weight is `2/π + 1/(π n)` up to an error of order `1/n²`.
-/

namespace Halfspace

open Real Finset Filter Topology

/-! ## A pair -/

section pair
variable {n : ℕ} {u : Fin n → ℝ} {t : ℝ}

theorem pair_lin (hu : IsPair u) (x : Cube n) : lin u x = 0 ∨ lin u x = 2 ∨ lin u x = -2 := by
  obtain ⟨i, j, s, s', -, hs, hs', rfl⟩ := hu
  have e : lin (fun l => (if l = i then s else 0) + (if l = j then s' else 0)) x = s * sg (x i) + s' * sg (x j) := by
    simp [lin, add_mul, sum_add_distrib]
  rw [e]
  rcases hs with rfl | rfl <;> rcases hs' with rfl | rfl <;> cases x i <;> cases x j <;> norm_num [sg]

theorem sd_small {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) : sd 0 y = 1 - y := by
  have : ⌊y / 2⌋ = 0 := Int.floor_eq_zero_iff.2 ⟨by linarith, by linarith⟩
  simp only [sd, ite_true, this, Int.cast_zero, mul_zero, zero_add]
  rw [abs_of_nonpos (by linarith)]; ring

/-- The rounding error for a pair. -/
theorem pair_sd (hu : IsPair u) (t0 : 0 < t) (t1 : t ≤ 1 / 2) :
    Ex (fun x => sd 0 (lin (t • u) x) ^ 2) = 1 / 2 + (1 - 2 * t) ^ 2 / 2 := by
  have e : ∀ x, sd 0 (lin (t • u) x) ^ 2 = 1 - t * (1 - t) * lin u x ^ 2 := fun x => by
    have h2 : sd 0 (t * 2) = 1 - t * 2 := sd_small (by linarith) (by linarith)
    rw [lin_smul]
    rcases pair_lin hu x with h | h | h <;> rw [h]
    · rw [mul_zero, sd_small le_rfl zero_le_one]; ring
    · rw [h2]; ring
    · rw [mul_neg, sd_neg, h2]; ring
  rw [Ex_congr e, Ex_sub, Ex_const, Ex_mul_left, Ex_sq, hu.dot_self]; ring

theorem pair_H (hu : IsPair u) (t0 : 0 < t) (t1 : t ≤ 1 / 2) : Ex (fun x => H 0 (lin (t • u) x)) = t := by
  simp only [H_zero_eq]
  rw [Ex_div, Ex_sub, Ex_add, Ex_sq, Ex_const, pair_sd hu t0 t1, dot_smul_left, dot_smul_right, hu.dot_self]; ring

/-- The excess of a pair is zero. -/
theorem pair_Delta (hu : IsPair u) (t0 : 0 < t) (t1 : t ≤ 1 / 2) : Delta 0 (t • u) = 0 := by
  have e : dot (t • u) (t • u) = 2 * t ^ 2 := by rw [dot_smul_left, dot_smul_right, hu.dot_self]; ring
  rw [Delta_small _ (by rw [e]; positivity) (by rw [e]; nlinarith), pair_H hu t0 t1, e]
  field_simp; ring

end pair

/-! ## Wallis' product -/

/-- The probability of a tie among `2 j` signs. -/
noncomputable def tie (j : ℕ) : ℝ := (j.centralBinom : ℝ) / 4 ^ j

theorem tie_pos (j : ℕ) : 0 < tie j := div_pos (by exact_mod_cast j.centralBinom_pos) (by positivity)

theorem tie_succ (j : ℕ) : tie (j + 1) = tie j * ((2 * j + 1) / (2 * j + 2)) := by
  have h : ((j : ℝ) + 1) * ((j + 1).centralBinom : ℝ) = 2 * (2 * j + 1) * (j.centralBinom : ℝ) := by
    exact_mod_cast j.succ_mul_centralBinom_succ
  have e : ((j + 1).centralBinom : ℝ) = 2 * (2 * j + 1) * (j.centralBinom : ℝ) / (j + 1) := by
    rw [← h]; field_simp
  rw [tie, tie, e, pow_succ]; field_simp; ring

theorem tie_wallis (j : ℕ) : (2 * j + 1) * tie j ^ 2 = (Wallis.W j)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  induction j with
  | zero => simp [tie, Wallis.W]
  | succ j ih =>
    refine Eq.trans ?_ ih
    rw [tie_succ, Wallis.W_succ]; push_cast; field_simp; ring

theorem tie_lim : Tendsto (fun j : ℕ => (2 * j + 1) * tie j ^ 2) atTop (𝓝 (2 / π)) := by
  simp only [tie_wallis]
  rw [← inv_div]; exact Wallis.tendsto_W_nhds_pi_div_two.inv₀ (by positivity)

theorem ratio_lim (r s : ℝ) (hs : 0 < s) : Tendsto (fun j : ℕ => (4 * j + r) / (4 * j + s)) atTop (𝓝 1) := by
  have h : ∀ j : ℕ, (4 * j + r) / (4 * j + s) = 1 + (r - s) / (4 * j + s) := fun j => by
    have : (0 : ℝ) < 4 * j + s := by positivity
    field_simp; ring
  simp only [h]
  have := (tendsto_const_nhds (x := r - s)).div_atTop
    (tendsto_atTop_add_const_right atTop s ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop four_pos))
  simpa using this.const_add 1

/-- `(4 j + 1) (tie j)²` increases to `4/π`. -/
theorem tie_upper (j : ℕ) : (4 * j + 1) * tie j ^ 2 < 4 / π := by
  have mono : StrictMono fun j : ℕ => (4 * j + 1) * tie j ^ 2 := strictMono_nat_of_lt_succ fun j => by
    have h : (4 * (j : ℝ) + 1) < (4 * ((j + 1 : ℕ) : ℝ) + 1) * ((2 * j + 1) / (2 * j + 2)) ^ 2 := by
      push_cast; rw [div_pow, ← mul_div_assoc, lt_div_iff₀ (by positivity)]; nlinarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
    calc (4 * (j : ℝ) + 1) * tie j ^ 2 < _ * tie j ^ 2 := mul_lt_mul_of_pos_right h (pow_pos (tie_pos j) 2)
      _ = _ := by rw [tie_succ]; ring
  have lim : Tendsto (fun j : ℕ => (4 * j + 1) * tie j ^ 2) atTop (𝓝 (4 / π)) := by
    have := (tie_lim.mul (ratio_lim 1 2 two_pos)).const_mul 2
    convert this using 2 with j
    · field_simp; ring
    · ring
  exact (mono (Nat.lt_succ_self j)).trans_le (mono.monotone.ge_of_tendsto lim _)

/-- `(2 j + 1)² (tie j)² / (4 j + 3)` decreases to `1/π`. -/
theorem tie_lower (j : ℕ) : 1 / π < (2 * j + 1) ^ 2 * tie j ^ 2 / (4 * j + 3) := by
  have anti : StrictAnti fun j : ℕ => (2 * j + 1) ^ 2 * tie j ^ 2 / (4 * j + 3) := strictAnti_nat_of_succ_lt fun j => by
    have h : (2 * ((j + 1 : ℕ) : ℝ) + 1) ^ 2 * ((2 * j + 1) / (2 * j + 2)) ^ 2 / (4 * ((j + 1 : ℕ) : ℝ) + 3)
        < (2 * (j : ℝ) + 1) ^ 2 / (4 * j + 3) := by
      push_cast
      rw [div_pow, ← mul_div_assoc, div_div, div_lt_div_iff₀ (by positivity) (by positivity)]
      have : 0 < (2 * (j : ℝ) + 1) ^ 2 := by positivity
      nlinarith
    calc _ = _ * tie j ^ 2 := by rw [tie_succ]; ring
      _ < (2 * (j : ℝ) + 1) ^ 2 / (4 * j + 3) * tie j ^ 2 := mul_lt_mul_of_pos_right h (pow_pos (tie_pos j) 2)
      _ = _ := by ring
  have lim : Tendsto (fun j : ℕ => (2 * j + 1) ^ 2 * tie j ^ 2 / (4 * j + 3)) atTop (𝓝 (1 / π)) := by
    have := (tie_lim.mul (ratio_lim 2 3 three_pos)).const_mul (1 / 2)
    convert this using 2 with j
    · field_simp; ring
    · ring
  exact (anti.antitone.le_of_tendsto lim _).trans_lt (anti (Nat.lt_succ_self j))

/-! ## The coefficients of majority -/

/-- The number of points with `k` positive signs. -/
theorem card_plus (n k : ℕ) : #{x : Cube n | #{i | x i = true} = k} = n.choose k := by
  have := card_powersetCard k (univ : Finset (Fin n))
  rw [card_univ, Fintype.card_fin] at this
  rw [← this]
  refine card_bij' (fun x _ => ({i | x i = true} : Finset (Fin n))) (fun s _ i => decide (i ∈ s)) ?_ ?_ ?_ ?_ <;> simp [mem_powersetCard]

theorem Ex_card (n k : ℕ) : Ex (fun x : Cube n => if #{i | x i = true} = k then 1 else 0) = (n.choose k : ℝ) / 2 ^ n := by
  rw [Ex, sum_boole, card_plus]

theorem lin_one {n : ℕ} (x : Cube n) : lin (fun _ => 1) x = 2 * (#{i | x i = true} : ℝ) - n := by
  have h : ∀ i, 1 * sg (x i) = 2 * (if x i = true then 1 else 0) - 1 := fun i => by cases x i <;> norm_num [sg]
  rw [lin, sum_congr rfl fun i _ => h i, sum_sub_distrib, ← mul_sum, sum_boole]; simp

/-- All coefficients are equal. -/
theorem coef_symm {n : ℕ} (i : Fin (n + 1)) : Ex (fun x : Cube (n + 1) => Real.sign (lin (fun _ => 1) x) * sg (x i))
    = Ex fun x : Cube (n + 1) => Real.sign (lin (fun _ => 1) x) * sg (x 0) := by
  rw [← Ex_equiv (Equiv.arrowCongr (Equiv.swap i 0) (Equiv.refl Bool))]
  refine Ex_congr fun x => ?_
  have h : lin (fun _ => 1) (Equiv.arrowCongr (Equiv.swap i 0) (Equiv.refl Bool) x) = lin (fun _ => 1) x := by
    simp only [lin, Equiv.arrowCongr_apply, Equiv.coe_refl, Function.comp_apply, id]
    exact Equiv.sum_comp (Equiv.swap i 0).symm fun l => 1 * sg (x l)
  rw [h]; simp

theorem coef_zero (n : ℕ) : Ex (fun x : Cube (n + 1) => Real.sign (lin (fun _ => 1) x) * sg (x 0))
    = Ex fun x : Cube n => (Real.sign (1 + lin (fun _ => 1) x) - Real.sign (-1 + lin (fun _ => 1) x)) / 2 := by
  rw [Ex_succ]
  refine Ex_congr fun x => ?_
  simp only [lin_cons, Fin.cons_zero]
  simp only [sg, ite_true, Bool.false_eq_true, ite_false, Fin.tail_def]
  ring_nf

theorem coef_odd (j : ℕ) : Ex (fun x : Cube (2 * j + 1) => Real.sign (lin (fun _ => 1) x) * sg (x 0)) = tie j := by
  have h : (tie j : ℝ) = ((2 * j).choose j : ℝ) / 2 ^ (2 * j) := by
    rw [tie, Nat.centralBinom_eq_two_mul_choose, pow_mul]; norm_num
  rw [coef_zero, h, ← Ex_card]
  refine Ex_congr fun x => ?_
  rw [lin_one]
  set c := #{i | x i = true}
  push_cast
  rcases lt_trichotomy c j with g | g | g
  · have g' : (c : ℝ) + 1 ≤ j := by exact_mod_cast g
    rw [ite_eq_right g.ne, Real.sign_of_neg (by linarith), Real.sign_of_neg (by linarith)]; norm_num
  · rw [ite_eq_left g, g, Real.sign_of_pos (by linarith), Real.sign_of_neg (by linarith)]; norm_num
  · have g' : (j : ℝ) + 1 ≤ c := by exact_mod_cast g
    rw [ite_eq_right g.ne', Real.sign_of_pos (by linarith), Real.sign_of_pos (by linarith)]; norm_num

theorem coef_even (j : ℕ) : Ex (fun x : Cube (2 * j + 1 + 1) => Real.sign (lin (fun _ => 1) x) * sg (x 0)) = tie (j + 1) := by
  have h : (tie (j + 1) : ℝ) = 1 / 2 * (((2 * j + 1).choose j : ℝ) / 2 ^ (2 * j + 1)) + 1 / 2 * (((2 * j + 1).choose (j + 1) : ℝ) / 2 ^ (2 * j + 1)) := by
    have e : (4 : ℝ) ^ (j + 1) = 2 * 2 ^ (2 * j + 1) := by rw [← pow_succ', show 2 * j + 1 + 1 = 2 * (j + 1) by ring, pow_mul]; norm_num
    rw [tie, Nat.centralBinom_eq_two_mul_choose, show 2 * (j + 1) = 2 * j + 1 + 1 by ring, Nat.choose_succ_succ, e]
    push_cast; field_simp
  rw [coef_zero, h, ← Ex_card, ← Ex_card, ← Ex_mul_left, ← Ex_mul_left, ← Ex_add]
  refine Ex_congr fun x => ?_
  rw [lin_one]
  set c := #{i | x i = true}
  push_cast
  rcases lt_trichotomy c j with g | g | g
  · have g' : (c : ℝ) + 1 ≤ j := by exact_mod_cast g
    rw [ite_eq_right g.ne, ite_eq_right (by omega), Real.sign_of_neg (by linarith), Real.sign_of_neg (by linarith)]; norm_num
  · rw [ite_eq_left g, ite_eq_right (by omega), g, Real.sign_of_neg (show -1 + (2 * (j : ℝ) - (2 * j + 1)) < 0 by linarith),
      show 1 + (2 * (j : ℝ) - (2 * j + 1)) = 0 by ring, Real.sign_zero]; norm_num
  · rcases (Nat.succ_le_of_lt g).eq_or_lt with g | g
    · have g' : (c : ℝ) = j + 1 := by exact_mod_cast g.symm
      rw [ite_eq_right (by omega), ite_eq_left g.symm, g', Real.sign_of_pos (show 0 < 1 + (2 * ((j : ℝ) + 1) - (2 * j + 1)) by linarith),
        show -1 + (2 * ((j : ℝ) + 1) - (2 * j + 1)) = 0 by ring, Real.sign_zero]; norm_num
    · have g' : (j : ℝ) + 1 + 1 ≤ c := by exact_mod_cast g
      rw [ite_eq_right (by omega), ite_eq_right (by omega), Real.sign_of_pos (by linarith), Real.sign_of_pos (by linarith)]; norm_num

/-! ## The weight of majority -/

theorem W_one (n : ℕ) : W (fun _ : Fin (n + 1) => (√((n + 1 : ℕ) : ℝ))⁻¹)
    = (n + 1 : ℕ) * Ex (fun x : Cube (n + 1) => Real.sign (lin (fun _ => 1) x) * sg (x 0)) ^ 2 := by
  have e : (fun _ : Fin (n + 1) => (√((n + 1 : ℕ) : ℝ))⁻¹) = (√((n + 1 : ℕ) : ℝ))⁻¹ • fun _ => (1 : ℝ) := by funext i; simp
  rw [e, W_smul _ (inv_pos.2 (sqrt_pos.2 (by positivity))), W, sum_congr rfl fun i _ => by rw [coef_symm i]]
  simp

/-- Majority on an even number of coordinates, with the value `0` on ties: the weight is below `2/π`. -/
theorem majority_even (n : ℕ) (hn : Even n) (n0 : n ≠ 0) :
    W (fun _ : Fin n => (√(n : ℝ))⁻¹) = n * (n.choose (n / 2) : ℝ) ^ 2 / 4 ^ n ∧ W (fun _ : Fin n => (√(n : ℝ))⁻¹) < 2 / π := by
  obtain ⟨j, rfl⟩ : ∃ j, n = 2 * j + 1 + 1 := by
    obtain ⟨l, rfl⟩ := hn; exact ⟨l - 1, by omega⟩
  rw [W_one, coef_even]
  constructor
  · rw [tie, Nat.centralBinom_eq_two_mul_choose, show (2 * j + 1 + 1) / 2 = j + 1 by omega, div_pow, ← pow_mul,
      show (j + 1) * 2 = 2 * j + 1 + 1 by ring, show 2 * (j + 1) = 2 * j + 1 + 1 by ring, mul_div_assoc]
  · have h := tie_upper (j + 1)
    have := pow_pos (tie_pos (j + 1)) 2
    push_cast at h ⊢
    have e : 2 / π = 4 / π / 2 := by ring
    rw [e]; nlinarith

/-- Majority on an odd number of coordinates: the weight is `2/π + 1/(π n)`, up to an error of order `1/n²`. -/
theorem majority_odd (n : ℕ) (hn : Odd n) :
    2 / π + 1 / (π * n) < W (fun _ : Fin n => (√(n : ℝ))⁻¹) ∧ W (fun _ : Fin n => (√(n : ℝ))⁻¹) < 2 / π + 1 / (π * (n - 1 / 2)) := by
  obtain ⟨j, rfl⟩ := hn
  rw [W_one, coef_odd]
  have j0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  push_cast
  constructor
  · have h := tie_lower j
    rw [lt_div_iff₀ (by positivity)] at h
    have e : 2 / π + 1 / (π * (2 * j + 1)) = 1 / π * (4 * j + 3) / (2 * j + 1) := by field_simp; ring
    rw [e, div_lt_iff₀ (by positivity)]; linarith
  · have h := tie_upper j
    have e : 2 / π + 1 / (π * (2 * j + 1 - 1 / 2)) = 4 / π / (4 * j + 1) * (2 * j + 1) := by
      have : (2 * (j : ℝ) + 1 - 1 / 2) = (4 * j + 1) / 2 := by ring
      rw [this]; field_simp; ring
    rw [e, mul_comm]
    exact mul_lt_mul_of_pos_right (by rw [lt_div_iff₀ (by positivity)]; linarith) (by positivity)

end Halfspace
