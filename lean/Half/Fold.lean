import Half.SliceCos

/-! # The integer formulas, folded at `π / 2` -/

namespace Halfspace

open Real Filter Topology MeasureTheory Finset

lemma cos_int_mul_pi' (j : ℤ) : cos (j * π) = if j % 2 = 0 then 1 else -1 := by
  split_ifs with h
  · obtain ⟨r, hr⟩ := Int.dvd_of_emod_eq_zero h
    rw [hr, show ((2 * r : ℤ) : ℝ) * π = r * (2 * π) by push_cast; ring, cos_int_mul_two_pi]
  · obtain ⟨r, hr⟩ : ∃ r, j = 2 * r + 1 := ⟨j / 2, by omega⟩
    rw [hr, show ((2 * r + 1 : ℤ) : ℝ) * π = π + r * (2 * π) by push_cast; ring, cos_add_int_mul_two_pi, cos_pi]

/-- The factor `g` of the first moment: `1` or `cos`. -/
noncomputable def gA (p : ℤ) (u : ℝ) : ℝ := if p = 0 then 1 else cos u

/-- The factor of the sign: `cot` or `1 / sin`. -/
noncomputable def gS (p : ℤ) (u : ℝ) : ℝ := if p = 0 then cos u / sin u else 1 / sin u

lemma fold_int {f : ℝ → ℝ} (hf : Continuous f) : ∫ u in (0)..π, f u = ∫ u in (0)..(π / 2), (f u + f (π - u)) := by
  have h2 := intervalIntegral.integral_comp_sub_left (a := 0) (b := π / 2) f π
  rw [sub_zero, show π - π / 2 = π / 2 by ring] at h2
  rw [intervalIntegral.integral_add (hf.intervalIntegrable _ _) (Continuous.intervalIntegrable (by fun_prop) _ _), h2,
    intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)]

lemma cos_natAbs (j : ℤ) (u : ℝ) : cos (j.natAbs * u) = cos (j * u) := by
  rw [Nat.cast_natAbs, Int.cast_abs]
  rcases abs_choice (j : ℝ) with h | h <;> rw [h]
  rw [neg_mul, cos_neg]

lemma sin_pos' {u : ℝ} (hu : u ∈ Set.Ioc 0 (π / 2)) : 0 < sin u := sin_pos_of_pos_of_lt_pi hu.1 (by linarith [hu.2, pi_pos])

lemma cos_nonneg' {u : ℝ} (hu : u ∈ Set.Ioc 0 (π / 2)) : 0 ≤ cos u :=
  cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [hu.1, pi_pos]) hu.2

lemma fold_fej (j : ℤ) {u : ℝ} (hu : u ∈ Set.Ioc 0 (π / 2)) :
    fej j.natAbs u + fej j.natAbs (π - u) = 2 * ((1 - cos (j * u) * gA (j % 2) u) / sin u ^ 2) := by
  have hs := sin_pos' hu
  have hc := cos_nonneg' hu
  have hsc := sin_sq_add_cos_sq u
  have h1 := fej_mul u j.natAbs
  have h2 := fej_mul (π - u) j.natAbs
  rw [cos_natAbs] at h1 h2
  rw [cos_pi_sub, show (j : ℝ) * (π - u) = j * π - j * u by ring, cos_sub, sin_int_mul_pi, zero_mul, add_zero] at h2
  have hc1 : 1 - cos u ≠ 0 := by
    intro h; have : sin u ^ 2 = 0 := by nlinarith
    exact (pow_pos hs 2).ne' this
  have hc2 : 1 + cos u ≠ 0 := by positivity
  rw [mul_div_assoc', eq_div_iff (by positivity), show sin u ^ 2 = (1 - cos u) * (1 + cos u) by linarith]
  have : (fej j.natAbs u + fej j.natAbs (π - u)) * ((1 - cos u) * (1 + cos u))
      = (1 + cos u) * ((1 - cos u) * fej j.natAbs u) + (1 - cos u) * ((1 - -cos u) * fej j.natAbs (π - u)) := by ring
  rw [this, h1, h2, cos_int_mul_pi', gA]
  split_ifs <;> ring

lemma fold_cont {f g : ℝ → ℝ} (hf : Continuous f) (h : ∀ u ∈ Set.Ioc 0 (π / 2), f u = g u) : IntegrableOn g (Set.Ioc 0 (π / 2)) :=
  (hf.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).congr_fun h measurableSet_Ioc

lemma fold_congr {f g : ℝ → ℝ} (h : ∀ u ∈ Set.Ioc 0 (π / 2), f u = g u) : ∫ u in (0)..(π / 2), f u = ∫ u in Set.Ioc 0 (π / 2), g u := by
  rw [intervalIntegral.integral_of_le (by positivity)]
  exact setIntegral_congr_fun measurableSet_Ioc h

theorem abs_fold (j : ℤ) : IntegrableOn (fun u => (1 - cos (j * u) * gA (j % 2) u) / sin u ^ 2) (Set.Ioc 0 (π / 2)) ∧
    |(j : ℝ)| = (2 / π) * ∫ u in Set.Ioc 0 (π / 2), (1 - cos (j * u) * gA (j % 2) u) / sin u ^ 2 := by
  have hc := fej_cont j.natAbs
  have h := fej_int j.natAbs
  rw [fold_int hc, fold_congr (fun u hu => fold_fej j hu), integral_const_mul, Nat.cast_natAbs, Int.cast_abs] at h
  refine ⟨fold_cont (f := fun u => (fej j.natAbs u + fej j.natAbs (π - u)) / 2) (by fun_prop) fun u hu => by
    rw [fold_fej j hu]; ring, ?_⟩
  rw [div_mul_eq_mul_div, h]; field_simp

lemma fold_cfe (n : ℕ) {u : ℝ} (hu : u ∈ Set.Ioc 0 (π / 2)) :
    cfe n u + cfe n (π - u) = 2 * (sin (n * u) * gS ((n : ℤ) % 2) u) := by
  have hs := sin_pos' hu
  have h1 := cfe_mul u n
  have h2 := cfe_mul (π - u) n
  have hs2 : 0 < sin (u / 2) := sin_pos_of_pos_of_lt_pi (by linarith [hu.1]) (by linarith [hu.2, pi_pos])
  have hc2 : 0 < cos (u / 2) := cos_pos_of_mem_Ioo ⟨by linarith [hu.1, pi_pos], by linarith [hu.2, pi_pos]⟩
  have e0 : cos ((n : ℤ) * π) = if (n : ℤ) % 2 = 0 then 1 else -1 := cos_int_mul_pi' n
  push_cast at e0
  rw [show (π - u) / 2 = π / 2 - u / 2 by ring, sin_pi_div_two_sub, cos_pi_div_two_sub, show (n : ℝ) * (π - u) = n * π - n * u by ring,
    sin_sub, sin_nat_mul_pi, zero_mul, zero_sub, e0] at h2
  have e1 : sin u = 2 * sin (u / 2) * cos (u / 2) := by rw [← sin_two_mul]; ring_nf
  have e2 : cos u = cos (u / 2) ^ 2 - sin (u / 2) ^ 2 := by rw [← cos_two_mul']; ring_nf
  have e3 := sin_sq_add_cos_sq (u / 2)
  have h3 : cfe n u = sin (n * u) * cos (u / 2) / sin (u / 2) := by rw [eq_div_iff hs2.ne', ← h1]; ring
  have h4 : cfe n (π - u) = -((if (n : ℤ) % 2 = 0 then 1 else -1) * sin (n * u)) * sin (u / 2) / cos (u / 2) := by
    rw [eq_div_iff hc2.ne', ← h2]; ring
  rw [h3, h4, gS]
  split_ifs
  · rw [e1, e2]; field_simp; ring
  · rw [e1]; field_simp; linear_combination sin (n * u) * e3

theorem sign_fold_nat (n : ℕ) : IntegrableOn (fun u => sin (n * u) * gS ((n : ℤ) % 2) u) (Set.Ioc 0 (π / 2)) ∧
    Real.sign (n : ℝ) = (2 / π) * ∫ u in Set.Ioc 0 (π / 2), sin (n * u) * gS ((n : ℤ) % 2) u := by
  have hc := cfe_cont n
  refine ⟨fold_cont (f := fun u => (cfe n u + cfe n (π - u)) / 2) (by fun_prop) fun u hu => by
    rw [fold_cfe n hu]; ring, ?_⟩
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have h := cfe_int n hn
  rw [fold_int hc, fold_congr (fun u hu => fold_cfe n hu), integral_const_mul] at h
  rw [Real.sign_of_pos (by exact_mod_cast Nat.pos_of_ne_zero hn), div_mul_eq_mul_div, h, div_self pi_ne_zero]

theorem sign_fold (j : ℤ) : IntegrableOn (fun u => sin (j * u) * gS (j % 2) u) (Set.Ioc 0 (π / 2)) ∧
    Real.sign (j : ℝ) = (2 / π) * ∫ u in Set.Ioc 0 (π / 2), sin (j * u) * gS (j % 2) u := by
  rcases le_total 0 j with h | h
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h
    simpa using sign_fold_nat n
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -j by omega)
    obtain rfl : j = -(n : ℤ) := by omega
    obtain ⟨h1, h2⟩ := sign_fold_nat n
    have e : (-(n : ℤ)) % 2 = (n : ℤ) % 2 := by omega
    rw [e]
    push_cast
    simp only [neg_mul, sin_neg, Real.sign_neg]
    refine ⟨h1.neg, ?_⟩
    rw [integral_neg, h2]; ring

/-! ### Means -/

/-- `∏ cos (u k_i)` -/
noncomputable def psi {n : ℕ} (k : Fin n → ℝ) (u : ℝ) : ℝ := ∏ i, cos (u * k i)

lemma psi_eq {n : ℕ} (k : Fin n → ℝ) (u : ℝ) : Ex (fun x => cos (lin k x * u)) = psi k u := by
  have := Ex_cos (fun i => u * k i) 0
  rw [cos_zero, one_mul] at this
  rw [psi, ← this]
  refine Ex_congr fun x => ?_
  congr 1; simp only [lin, sum_mul, add_zero]; exact sum_congr rfl fun i _ => by ring

lemma psi_cont {n : ℕ} (k : Fin n → ℝ) : Continuous (psi k) := by unfold psi; fun_prop

lemma psi_le {n : ℕ} (k : Fin n → ℝ) (u : ℝ) : |psi k u| ≤ exp (-(1 / 2) * D k u ^ 2) := by
  rw [psi, abs_prod, D_sq, mul_sum, exp_sum]
  refine Finset.prod_le_prod₀ (fun i _ => abs_nonneg _) fun i _ => (abs_cos_le _).trans (le_of_eq ?_)
  congr 1; ring

lemma psi_abs_le_one {n : ℕ} (k : Fin n → ℝ) (u : ℝ) : |psi k u| ≤ 1 := by
  rw [psi, abs_prod]; exact prod_le_one₀ (fun i _ => abs_nonneg _) fun i _ => abs_cos_le_one _

lemma integral_Ex_on {n : ℕ} {s : Set ℝ} (f : Cube n → ℝ → ℝ) (hf : ∀ x, IntegrableOn (f x) s) :
    IntegrableOn (fun u => Ex fun x => f x u) s ∧ ∫ u in s, Ex (fun x => f x u) = Ex fun x => ∫ u in s, f x u := by
  unfold Ex
  refine ⟨(integrable_finsetSum _ fun x _ => hf x).div_const _, ?_⟩
  rw [integral_div, integral_finsetSum _ fun x _ => hf x]

/-- The values of an integer form, as integers. -/
lemma lin_int' {n : ℕ} (k : Fin n → ℤ) (x : Cube n) : ∃ l : ℤ, lin (fun i => (k i : ℝ)) x = l ∧ l % 2 = (∑ i, k i) % 2 := by
  obtain ⟨l, hl⟩ := lin_int k x
  exact ⟨(∑ i, k i) + 2 * l, by rw [hl]; push_cast; ring, by omega⟩

theorem Ex_abs_fold {n : ℕ} (k : Fin n → ℤ) (p : ℤ) (hp : (∑ i, k i) % 2 = p) :
    Ex (fun x => |lin (fun i => (k i : ℝ)) x|)
      = (2 / π) * ∫ u in Set.Ioc 0 (π / 2), (1 - psi (fun i => (k i : ℝ)) u * gA p u) / sin u ^ 2 := by
  have h : ∀ x, IntegrableOn (fun u => (1 - cos (lin (fun i => (k i : ℝ)) x * u) * gA p u) / sin u ^ 2) (Set.Ioc 0 (π / 2)) ∧
      |lin (fun i => (k i : ℝ)) x| = (2 / π) * ∫ u in Set.Ioc 0 (π / 2), (1 - cos (lin (fun i => (k i : ℝ)) x * u) * gA p u) / sin u ^ 2 := fun x => by
    obtain ⟨l, h1, h2⟩ := lin_int' k x
    rw [h1, ← hp, ← h2]; exact abs_fold l
  rw [Ex_congr fun x => (h x).2, Ex_mul_left, ← (integral_Ex_on _ fun x => (h x).1).2]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioc fun u _ => ?_
  rw [Ex_div, Ex_sub, Ex_const, Ex_mul_right, psi_eq]

theorem Ex_sign_fold {n : ℕ} (k : Fin n → ℤ) (p : ℤ) (hp : (∑ i, k i) % 2 = p) (Y : Cube n → ℝ) :
    IntegrableOn (fun u => Ex (fun x => sin (lin (fun i => (k i : ℝ)) x * u) * Y x) * gS p u) (Set.Ioc 0 (π / 2)) ∧
    Ex (fun x => Real.sign (lin (fun i => (k i : ℝ)) x) * Y x)
      = (2 / π) * ∫ u in Set.Ioc 0 (π / 2), Ex (fun x => sin (lin (fun i => (k i : ℝ)) x * u) * Y x) * gS p u := by
  have h : ∀ x, IntegrableOn (fun u => sin (lin (fun i => (k i : ℝ)) x * u) * gS p u) (Set.Ioc 0 (π / 2)) ∧
      Real.sign (lin (fun i => (k i : ℝ)) x) = (2 / π) * ∫ u in Set.Ioc 0 (π / 2), sin (lin (fun i => (k i : ℝ)) x * u) * gS p u := fun x => by
    obtain ⟨l, h1, h2⟩ := lin_int' k x
    rw [h1, ← hp, ← h2]; exact sign_fold l
  have h3 := integral_Ex_on _ fun x => (h x).1.mul_const (Y x)
  have e : ∀ u, Ex (fun x => sin (lin (fun i => (k i : ℝ)) x * u) * gS p u * Y x)
      = Ex (fun x => sin (lin (fun i => (k i : ℝ)) x * u) * Y x) * gS p u := fun u => by
    rw [← Ex_mul_right]; exact Ex_congr fun x => by ring
  simp only [e] at h3
  refine ⟨h3.1, ?_⟩
  rw [h3.2, ← Ex_mul_left]
  refine Ex_congr fun x => ?_
  rw [(h x).2, integral_mul_const]; ring

end Halfspace
