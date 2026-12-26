import Half.HeadGain
import Half.Moment

/-! # A lower bound for the first absolute moment from the sizes of the coefficients -/

namespace Halfspace.Y
open Real Finset MeasureTheory
noncomputable section

def radius (x : ℝ) : ℝ := √(2 / π * (8 + 4 * x ^ 2) / (8 + 8 * x ^ 2 + 3 * x ^ 4))

lemma radius_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : radius b ≤ radius a := by
  apply sqrt_le_sqrt
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hh : 0 ≤ (2 / π) * (b ^ 2 - a ^ 2) * (32 + 24 * (a ^ 2 + b ^ 2) + 12 * a ^ 2 * b ^ 2) :=
    mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr (pow_le_pow_left₀ ha hab 2))) (by positivity)
  linarith

lemma radius_pm {a : ℝ} (ha : a ≠ 0) (ha' : |a| < 1) :
    radius a ≤ |a| * ((1 / a ^ 2) * pm (1 / a ^ 2)) := by
  have hp : 0 < a ^ 2 := by positivity
  have hs : 1 < 1 / a ^ 2 := by
    rw [lt_div_iff₀ hp, one_mul, ← sq_abs a]
    nlinarith [abs_nonneg a]
  have hm := Rw_pm hs
  have hR : 0 < Rw (1 / a ^ 2) := by unfold Rw; positivity
  have hpm : 0 ≤ pm (1 / a ^ 2) := pm_nonneg
  apply (sqrt_le_left (by positivity)).mpr
  rw [mul_pow, mul_pow, sq_abs]
  calc _ = (2 / π / Rw (1 / a ^ 2)) * (1 / a ^ 2) := by
            unfold Rw
            field_simp
            ring
    _ ≤ pm (1 / a ^ 2) ^ 2 * (1 / a ^ 2) :=
          mul_le_mul_of_nonneg_right ((div_le_iff₀ hR).mpr (by linarith)) (by positivity)
    _ = _ := by field_simp

lemma integral_one {a : ℝ} (ha : a ≠ 0) (ha' : |a| < 1) :
    IntegrableOn (fun t => (1 - |cos (t * a)| ^ (1 / a ^ 2 : ℝ)) / t ^ 2) (Set.Ioi 0) ∧
      radius a ≤ 2 / π * ∫ t in Set.Ioi (0 : ℝ), (1 - |cos (t * a)| ^ (1 / a ^ 2 : ℝ)) / t ^ 2 := by
  have a0 := abs_pos.mpr ha
  have a2 : 0 < a ^ 2 := by positivity
  have hs : 1 < 1 / a ^ 2 := by
    rw [lt_div_iff₀ a2, one_mul, ← sq_abs a]; nlinarith
  set g : ℝ → ℝ := fun x => (1 - |cos x| ^ (1 / a ^ 2 : ℝ)) / x ^ 2
  have he (t : ℝ) : (1 - |cos (t * a)| ^ (1 / a ^ 2 : ℝ)) / t ^ 2 = a ^ 2 * g (t * |a|) := by
    have hc : cos (t * a) = cos (t * |a|) := by
      rcases abs_choice a with h | h <;> rw [h]
      rw [mul_neg, cos_neg]
    unfold g
    rw [hc, mul_pow, sq_abs, mul_comm (t ^ 2) (a ^ 2), ← mul_div_assoc, mul_div_mul_left _ _ a2.ne']
  have hi : IntegrableOn g (Set.Ioi 0) := one_sub_cos_rpow_integrable hs.le
  simp only [he]
  constructor
  · exact ((integrableOn_Ioi_comp_mul_right_iff g 0 a0).2 (by rwa [zero_mul])).const_mul _
  have hh := integral_comp_mul_right_Ioi g 0 a0
  rw [zero_mul] at hh
  rw [integral_const_mul, hh, smul_eq_mul]
  refine (radius_pm ha ha').trans ((mul_le_mul_of_nonneg_left (int_cos_rpow hs) a0.le).trans_eq ?_)
  change |a| * (2 / π * ∫ x in Set.Ioi (0 : ℝ), g x) = _
  rw [← sq_abs a]; field_simp

theorem cube_integral {n : ℕ} (a : Fin n → ℝ) (ha : ∑ i, a i ^ 2 = 1) (hd : ∀ i, |a i| < 1) :
    ∑ i, a i ^ 2 * radius |a i| ≤ Ex (fun x => |lin a x|) := by
  set w : Fin n → ℝ := fun i => a i ^ 2
  set z : Fin n → ℝ → ℝ := fun i t => |cos (t * a i)| ^ (1 / a i ^ 2 : ℝ)
  have w0 (i) : 0 ≤ w i := sq_nonneg _
  have w1 : ∑ i, w i = 1 := ha
  have z0 (i t) : 0 ≤ z i t := rpow_nonneg (abs_nonneg _) _
  have hprod (t : ℝ) : ∏ i, cos (t * a i) ≤ ∑ i, w i * z i t := by
    refine (le_abs_self _).trans ?_
    rw [abs_prod]
    refine le_trans (le_of_eq (prod_congr rfl fun i _ => ?_))
      (geom_mean_le_arith_mean_weighted univ w (fun i => z i t) (fun i _ => w0 i) w1 fun i _ => z0 i t)
    unfold z w
    rcases eq_or_ne (a i) 0 with h | h
    · simp [h]
    · rw [← rpow_mul (abs_nonneg _), div_mul_cancel₀ _ (by positivity), rpow_one]
  have ji : ∀ i ∈ univ, IntegrableOn (fun t => w i * ((1 - z i t) / t ^ 2)) (Set.Ioi 0) := by
    intro i _
    rcases eq_or_ne (a i) 0 with h | h
    · simp [w, h]
    · exact (integral_one h (hd i)).1.const_mul _
  have hpt (t : ℝ) (_ : t ∈ Set.Ioi 0) :
      ∑ i, w i * ((1 - z i t) / t ^ 2) ≤ (1 - ∏ i, cos (t * a i)) / t ^ 2 := by
    calc _ = (1 - ∑ i, w i * z i t) / t ^ 2 := by
            nth_rw 2 [← w1]
            rw [← sum_sub_distrib, sum_div]
            exact sum_congr rfl fun i _ => by ring
      _ ≤ _ := div_le_div_of_nonneg_right (sub_le_sub_left (hprod t) _) (sq_nonneg _)
  have hi := moment_integrable a 0
  have he := moment_eq a 0
  simp only [add_zero] at he
  rw [he]
  simp only [mul_zero, cos_zero, one_mul] at hi ⊢
  have key := setIntegral_mono_on (integrable_finsetSum univ ji) hi measurableSet_Ioi hpt
  rw [integral_finsetSum univ ji] at key
  refine le_trans ?_ (mul_le_mul_of_nonneg_left key (by positivity : (0 : ℝ) ≤ 2 / π))
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [integral_const_mul, mul_left_comm (2 / π)]
  rcases eq_or_ne (a i) 0 with h | h
  · simp [w, h]
  · have hr : radius |a i| = radius (a i) := by simp [radius, Even.pow_abs (by decide : Even 4)]
    rw [hr]
    exact mul_le_mul_of_nonneg_left (integral_one h (hd i)).2 (w0 _)

end
end Halfspace.Y
