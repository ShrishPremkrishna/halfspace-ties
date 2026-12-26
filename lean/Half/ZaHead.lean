import Half.ZaWide
import Half.HeadMain

/-! # An intermediate fourth moment for a list containing the threshold -/

namespace Halfspace.Z.Head
open Real Finset
variable {n : ℕ}

/-- The variance of the regular part is one. Its phases alone force the
distance bound throughout the remaining intermediate frequencies. -/
lemma phase_gap (a : Fin n → ℝ) (s : ℝ) (T : Finset (Option (Fin n))) {R : ℝ}
    (hl : 1 ≤ R) (hu : R ≤ 7000) :
    let v : Option (Fin n) → ℝ := fun i => i.elim (-s) a
    ∑ i ∈ T, v i ^ 2 = 1 → (∀ i ∈ T, |v i| ≤ 1 / 45000000) →
    ∀ t : ℝ, 105000 ≤ t → t ≤ 120000000 →
      15 ≤ D (R⁻¹ • (Fin.cons (-s) a : Fin (n + 1) → ℝ)) t := by
  intro v hT hsmall t ht ht'
  have hr : 0 < R := by linarith
  have h1 : 15 ≤ t * R⁻¹ := by rw [← div_eq_mul_inv, le_div_iff₀ hr]; linarith
  have h2 : t * R⁻¹ ≤ 120000000 := by rw [← div_eq_mul_inv, div_le_iff₀ hr]; linarith
  rw [D_smul, D, le_sqrt (by norm_num) (sum_nonneg fun _ _ => sq_nonneg _)]
  have he : (∑ i, dpi (t * R⁻¹ * (Fin.cons (-s) a : Fin (n + 1) → ℝ) i) ^ 2) =
      ∑ i, dpi (t * R⁻¹ * v i) ^ 2 := by
    rw [Fin.sum_univ_succ, Fintype.sum_option]
    simp [v]
  rw [he]
  refine le_trans ?_ (sum_le_univ_sum_of_nonneg (s := T) fun _ => sq_nonneg _)
  rw [← mul_one ((15 : ℝ) ^ 2), ← hT, mul_sum]
  refine sum_le_sum fun i hi => ?_
  have hh := pow_le_pow_left₀ (by positivity) (regular_phase (hsmall i hi) h1 h2) 2
  rwa [mul_pow, sq_abs] at hh

lemma intermediate (a : Fin n → ℝ) (s : ℝ) (T : Finset (Option (Fin n))) :
    let v : Option (Fin n) → ℝ := fun i => i.elim (-s) a
    let V := ∑ i, v i ^ 2
    let β := ∑ i ∈ Tᶜ, v i ^ 4 / V ^ 2
    ∑ i ∈ T, v i ^ 2 = 1 → (∀ i ∈ T, |v i| ≤ 1 / 45000000) →
    1 ≤ V → (∑ i ∈ T, v i ^ 4) ≤ (1 / 45000000) ^ 2 →
    1 / 10 ^ 14 ≤ β → √V * β ≤ 6.3 / 10 ^ 11 →
    k0 * √V ≤ Ex fun x => |lin a x + -s| := by
  intro v V β hT hsmall hV hq hβ hcost
  have hV0 : 0 < V := by linarith
  have hr := sqrt_pos.mpr hV0
  have h1 := one_le_sqrt.mpr hV
  have h2 : √V ≤ 7000 := by linarith [mul_le_mul_of_nonneg_left hβ hr.le]
  have h3 : β ≤ 6.3 / 10 ^ 11 := by
    linarith [mul_le_mul_of_nonneg_right h1 (by linarith : 0 ≤ β)]
  let w : Fin (n + 1) → ℝ := Fin.cons (-s) a
  let u := (√V)⁻¹ • w
  have hu : ∑ i, u i ^ 2 = 1 := by
    have he : ∑ i, w i ^ 2 = V := by
      rw [Fin.sum_univ_succ]; simp [w, V, v, Fintype.sum_option]
    simp only [u, Pi.smul_apply, smul_eq_mul, mul_pow, ← mul_sum, he, inv_pow,
      sq_sqrt hV0.le, inv_mul_cancel₀ hV0.ne']
  have hu4 : ∑ i, u i ^ 4 = (∑ i ∈ T, v i ^ 4) / V ^ 2 + β := by
    have he : ∑ i, w i ^ 4 = ∑ i, v i ^ 4 := by
      rw [Fin.sum_univ_succ]; simp [w, v, Fintype.sum_option]
    have he' : (√V) ^ 4 = V ^ 2 := by rw [show 4 = 2 * 2 by decide, pow_mul, sq_sqrt hV0.le]
    simp only [u, Pi.smul_apply, smul_eq_mul, mul_pow, ← mul_sum, he, inv_pow, he']
    simp only [inv_mul_eq_div, β, ← sum_div, ← add_div, sum_add_sum_compl]
  have hlow : 1 / 10 ^ 14 ≤ ∑ i, u i ^ 4 := by
    rw [hu4]; exact hβ.trans (le_add_of_nonneg_left (by positivity))
  have hhigh : ∑ i, u i ^ 4 ≤ 7 / 10 ^ 11 := by
    have h4 := div_le_self (show 0 ≤ ∑ i ∈ T, v i ^ 4 from sum_nonneg fun _ _ => by positivity)
      (one_le_pow₀ hV (n := 2))
    linarith
  have hg := wide_moment hu hlow hhigh (phase_gap a s T h1 h2 hT hsmall)
  simp only [u, lin_smul, abs_mul, abs_of_pos (inv_pos.mpr hr), Ex_mul_left, w, mean_cons] at hg
  rwa [le_inv_mul_iff₀ hr, mul_comm] at hg

end Halfspace.Z.Head
