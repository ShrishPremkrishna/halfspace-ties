import Half.Defs
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation

/-! # Integrals of `|cos x| ^ n`, `n` real, against `1 / x ^ 2` and against a normal density -/

namespace Halfspace

open Real MeasureTheory Filter Topology

/-! ### Folding -/

lemma lfold (F : ℝ → ENNReal) : ∫⁻ x, F x = ∑' k : ℤ, ∫⁻ x in Set.Ioc 0 π, F (x + k * π) := by
  have h := (isAddFundamentalDomain_Ioc pi_pos 0).lintegral_eq_tsum'' F
  rw [zero_add] at h
  have hb : Function.Bijective (Set.codRestrict (fun n : ℤ => n • π) (AddSubgroup.zmultiples π) fun n => ⟨n, rfl⟩) :=
    (Equiv.ofInjective (fun n : ℤ => n • π) (zsmul_left_strictMono pi_pos).injective).bijective
  rw [h]
  refine ((Equiv.ofBijective _ hb).tsum_eq fun g : AddSubgroup.zmultiples π => ∫⁻ x in Set.Ioc 0 π, F (g +ᵥ x)).symm.trans ?_
  refine tsum_congr fun k => ?_
  refine lintegral_congr fun x => ?_
  congr 1
  change k • π + x = _
  rw [zsmul_eq_mul, add_comm]

/-- A periodic function times any function. -/
lemma lfold_mul {f : ℝ → ENNReal} (hf : Function.Periodic f π) (mf : Measurable f) {g : ℝ → ENNReal} (mg : Measurable g) :
    ∫⁻ x, f x * g x = ∫⁻ x in Set.Ioc 0 π, f x * ∑' k : ℤ, g (x + k * π) := by
  rw [lfold]
  have : ∀ (k : ℤ) x, f (x + k * π) = f x := fun k x => hf.int_mul k x
  simp only [this]
  rw [← lintegral_tsum fun k => (by fun_prop)]
  simp only [ENNReal.tsum_mul_left]

/-! ### The sum of `1 / (x + k π) ^ 2` -/

/-- the sum, with values in `[0, ∞]` -/
noncomputable def isq (x : ℝ) : ENNReal := ∑' k : ℤ, ENNReal.ofReal (1 / (x + k * π) ^ 2)

lemma isq_split (x : ℝ) : isq x = ENNReal.ofReal (1 / 4) * (isq (x / 2) + isq ((x + π) / 2)) := by
  have h : ∀ (y : ℝ) (e : ℝ), y = 2 * e → ENNReal.ofReal (1 / y ^ 2) = ENNReal.ofReal (1 / 4) * ENNReal.ofReal (1 / e ^ 2) := fun y e he => by
    rw [← ENNReal.ofReal_mul (by norm_num), he]; congr 1; rw [mul_pow, div_mul_div_comm]; norm_num
  unfold isq
  rw [← (Int.divModEquiv 2).symm.tsum_eq, tsum_prod', ← tsum_add, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun k => ?_
  rw [tsum_fintype, Fin.sum_univ_two, mul_add]
  congr 1 <;> refine h _ _ ?_ <;> simp [Int.divModEquiv] <;> ring

lemma inv_sin_sq_le {x : ℝ} (h0 : 0 < x) (h1 : x ≤ π / 2) : 1 / sin x ^ 2 ≤ 1 / x ^ 2 + 1 := by
  have hs : 0 < sin x := sin_pos_of_pos_of_lt_pi h0 (by linarith [pi_pos])
  rw [div_add_one (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
  have h2 : x * cos x ≤ sin x := by
    rcases h1.eq_or_lt with h | h
    · rw [h, cos_pi_div_two]; simp
    · have h3 := (lt_tan h0 h).le
      have hc : 0 < cos x := cos_pos_of_mem_Ioo ⟨by linarith, h⟩
      rwa [tan_eq_sin_div_cos, le_div_iff₀ hc] at h3
  have hc : 0 ≤ cos x := cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) h1
  have h3 := pow_le_pow_left₀ (by positivity) h2 2
  have := sin_sq_add_cos_sq x
  nlinarith

lemma inv_sin_sq_le_isq {x : ℝ} (hx : x ∈ Set.Ioo 0 π) (m : ℕ) : ENNReal.ofReal (1 / sin x ^ 2) ≤ isq x + ENNReal.ofReal ((1 / 2) ^ m) := by
  induction m generalizing x with
  | zero =>
    rw [pow_zero]
    have h : ∀ (y : ℝ) (k : ℤ), 0 < y → y ≤ π / 2 → sin y ^ 2 = sin x ^ 2 → y ^ 2 = (x + k * π) ^ 2 → ENNReal.ofReal (1 / sin x ^ 2) ≤ isq x + ENNReal.ofReal 1 :=
      fun y k h0 h1 h2 h3 => by
        rw [← h2]
        refine (ENNReal.ofReal_le_ofReal (inv_sin_sq_le h0 h1)).trans ?_
        rw [ENNReal.ofReal_add (by positivity) zero_le_one, h3]
        gcongr
        exact le_tsum (f := fun k : ℤ => ENNReal.ofReal (1 / (x + k * π) ^ 2)) k
    rcases le_total x (π / 2) with h1 | h1
    · exact h x 0 hx.1 h1 rfl (by simp)
    · exact h (π - x) (-1) (by linarith [hx.2]) (by linarith) (by rw [sin_pi_sub]) (by push_cast; ring)
  | succ m ih =>
    have hs : 0 < sin (x / 2) := sin_pos_of_pos_of_lt_pi (by linarith [hx.1]) (by linarith [hx.2, pi_pos])
    have hc : 0 < cos (x / 2) := cos_pos_of_mem_Ioo ⟨by linarith [hx.1, pi_pos], by linarith [hx.2]⟩
    have h1 := ih (x := x / 2) ⟨by linarith [hx.1], by linarith [hx.2, pi_pos]⟩
    have h2 := ih (x := (x + π) / 2) ⟨by linarith [hx.1, pi_pos], by linarith [hx.2]⟩
    have e : 1 / sin x ^ 2 = 1 / 4 * (1 / sin (x / 2) ^ 2 + 1 / sin ((x + π) / 2) ^ 2) := by
      rw [show (x + π) / 2 = x / 2 + π / 2 by ring, sin_add_pi_div_two, show sin x = 2 * sin (x / 2) * cos (x / 2) by rw [← sin_two_mul]; congr 1; ring]
      have := sin_sq_add_cos_sq (x / 2)
      field_simp; linear_combination -4 * this
    rw [e, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_add (by positivity) (by positivity), isq_split]
    refine (mul_le_mul_right (add_le_add h1 h2) _).trans (le_of_eq ?_)
    rw [show ((1 : ℝ) / 2) ^ (m + 1) = 1 / 4 * ((1 / 2) ^ m + (1 / 2) ^ m) by ring, ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_add (by positivity) (by positivity)]
    ring

theorem inv_sin_sq_le_tsum {x : ℝ} (hx : x ∈ Set.Ioo 0 π) : ENNReal.ofReal (1 / sin x ^ 2) ≤ isq x := by
  have h : Tendsto (fun m : ℕ => isq x + ENNReal.ofReal ((1 / 2) ^ m)) atTop (𝓝 (isq x + ENNReal.ofReal 0)) :=
    ((ENNReal.continuous_ofReal.tendsto 0).comp (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))).const_add _
  rw [ENNReal.ofReal_zero, add_zero] at h
  exact ge_of_tendsto' h fun m => inv_sin_sq_le_isq hx m

end Halfspace
