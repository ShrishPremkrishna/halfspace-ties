import Half.HeadSmooth
import Half.HeadWallis

/-! # Large coefficients beside a normal variable raise the first moment -/

namespace Halfspace

open Real MeasureTheory Filter Topology Finset

/-- The first moment of a normal variable of variance `A`. -/
lemma gauss_moment {A : ℝ} (hA : 0 < A) :
    IntegrableOn (fun x : ℝ => (1 - exp (-(A * x ^ 2 / 2))) / x ^ 2) (Set.Ioi 0) ∧
      (2 / π) * ∫ x in Set.Ioi (0 : ℝ), (1 - exp (-(A * x ^ 2 / 2))) / x ^ 2 = k0 * √A := by
  have hr := sqrt_pos.2 hA
  have e : ∀ x : ℝ, (1 - exp (-(A * x ^ 2 / 2))) / x ^ 2 = A * ((1 - exp (-(x * √A) ^ 2 / 2)) / (x * √A) ^ 2) := fun x => by
    rw [mul_pow, sq_sqrt hA.le, ← mul_div_assoc, mul_comm (x ^ 2) A, mul_div_mul_left _ _ hA.ne']; congr 3; ring
  simp only [e]
  constructor
  · have := (integrableOn_Ioi_comp_mul_right_iff (fun x : ℝ => (1 - exp (-x ^ 2 / 2)) / x ^ 2) 0 hr).2 (by rw [zero_mul]; exact one_sub_gauss_integrable)
    exact this.const_mul A
  · have := integral_comp_mul_right_Ioi (fun x : ℝ => (1 - exp (-x ^ 2 / 2)) / x ^ 2) 0 hr
    rw [zero_mul] at this
    rw [integral_const_mul, this, smul_eq_mul, k0_eq_int]
    nth_rw 1 [← mul_self_sqrt hA.le]
    field_simp

lemma one_integrable {B N : ℝ} (hB : 0 ≤ B) (hN : 1 ≤ N) : IntegrableOn (fun x => (1 - exp (-(B * x ^ 2 / 2)) * |cos x| ^ N) / x ^ 2) (Set.Ioi 0) := by
  have hc := cos_rpow_cont (n := N) (by linarith)
  have h : ∀ x, 0 ≤ 1 - exp (-(B * x ^ 2 / 2)) * |cos x| ^ N ∧ 1 - exp (-(B * x ^ 2 / 2)) * |cos x| ^ N ≤ (B + N + 1) * x ^ 2 := fun x => by
    have h1 := cos_rpow_nonneg (n := N) x
    have h2 := cos_rpow_le_one (n := N) (by linarith) x
    have h3 := one_sub_cos_rpow_le hN x
    have h4 : sin x ^ 2 ≤ x ^ 2 := by rw [← sq_abs, ← sq_abs x]; have := abs_sin_le_abs (x := x); gcongr
    have h5 := add_one_le_exp (-(B * x ^ 2 / 2))
    have hBx : 0 ≤ B * x ^ 2 := by positivity
    have h6 : exp (-(B * x ^ 2 / 2)) ≤ 1 := exp_le_one_iff.2 (by linarith)
    have h7 := exp_pos (-(B * x ^ 2 / 2))
    have h8 : N * sin x ^ 2 ≤ N * x ^ 2 := by gcongr
    refine ⟨by nlinarith, ?_⟩
    have h9 : 0 ≤ (1 - exp (-(B * x ^ 2 / 2))) * (1 - |cos x| ^ N) := mul_nonneg (by linarith) (by linarith)
    nlinarith [sq_nonneg x]
  refine div_sq_integrable (C := B + N + 1) (by fun_prop) (fun x => ?_) fun x => ?_ <;> rw [abs_of_nonneg (h x).1]
  · have := mul_nonneg (exp_pos (-(B * x ^ 2 / 2))).le (cos_rpow_nonneg (n := N) x); linarith
  · exact (h x).2

/-- One coordinate equal to `1`, with any exponent `N`, beside a normal variable of variance `B ≥ 1/4`. -/
theorem one_gain {B N : ℝ} (hB : 1 / 4 ≤ B) (hN : 1 ≤ N) (hA : 1.57 ≤ N + B) :
    k0 * √(N + B) * (1 + 0.00008 * N / (N + B) ^ 2) ≤ (2 / π) * ∫ x in Set.Ioi (0 : ℝ), (1 - exp (-(B * x ^ 2 / 2)) * |cos x| ^ N) / x ^ 2 := by
  have hi := one_integrable (B := B) (by linarith) hN
  set A := N + B with hAd
  set n := A - 1 / 4 with hn
  have hn1 : 1.32 ≤ n := by rw [hn]; linarith
  have n0 : 0 < n := by linarith
  set l := N / n with hl
  have l0 : 0 ≤ l := by positivity
  have l1 : l ≤ 1 := by rw [hl, div_le_one n0]; linarith
  have hln : n * l = N := by rw [hl]; field_simp
  obtain ⟨g1, g2⟩ := gauss_moment (A := A) (by linarith)
  obtain ⟨s1, s2⟩ := int_smooth (n := n) (by linarith)
  have hp := pm_gain hn1
  rw [show n + 1 / 4 = A by rw [hn]; ring] at hp
  have hpt : ∀ x ∈ Set.Ioi (0 : ℝ), (1 - l) * ((1 - exp (-(A * x ^ 2 / 2))) / x ^ 2) + l * ((1 - exp (-(x ^ 2 / 8)) * |cos x| ^ n) / x ^ 2)
      ≤ (1 - exp (-(B * x ^ 2 / 2)) * |cos x| ^ N) / x ^ 2 := fun x (hx : 0 < x) => by
    have h := geom_mean_le_arith_mean2_weighted (w₁ := 1 - l) (w₂ := l) (p₁ := exp (-(A * x ^ 2 / 2))) (p₂ := exp (-(x ^ 2 / 8)) * |cos x| ^ n)
      (by linarith) l0 (exp_pos _).le (mul_nonneg (exp_pos _).le (cos_rpow_nonneg x)) (by ring)
    rw [mul_rpow (exp_pos _).le (cos_rpow_nonneg x), ← exp_mul, ← exp_mul, ← rpow_mul (abs_nonneg _), hln, ← mul_assoc, ← exp_add,
      show -(A * x ^ 2 / 2) * (1 - l) + -(x ^ 2 / 8) * l = -(B * x ^ 2 / 2) by
        linear_combination x ^ 2 / 2 * hln - x ^ 2 / 2 * hAd - x ^ 2 / 2 * l * hn] at h
    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
    gcongr
    linarith
  have j1 := g1.const_mul (1 - l)
  have j2 := s1.const_mul l
  have key := setIntegral_mono_on (j1.add j2) hi measurableSet_Ioi hpt
  simp only [Pi.add_apply] at key
  rw [integral_add j1 j2, integral_const_mul, integral_const_mul] at key
  have key2 := mul_le_mul_of_nonneg_left key (show 0 ≤ 2 / π by positivity)
  have h3 := mul_le_mul_of_nonneg_left (hp.trans s2) l0
  have e : k0 * √A * (1 + 0.00008 * N / A ^ 2) = (1 - l) * (k0 * √A) + l * (k0 * √A * (1 + 0.00008 * n / A ^ 2)) := by rw [← hln]; ring
  have g3 : (1 - l) * (k0 * √A) = 2 / π * ((1 - l) * ∫ x in Set.Ioi (0 : ℝ), (1 - exp (-(A * x ^ 2 / 2))) / x ^ 2) := by rw [← g2]; ring
  rw [mul_add] at key2
  rw [e, g3]
  linarith

/-- The scaled version: a coordinate equal to `a`, a normal variable of variance `1`. -/
theorem one_gain' {a V : ℝ} (ha : a ≠ 0) (ha2 : |a| ≤ 2) (h1 : 1 + a ^ 2 ≤ V) (hV : 1.57 * a ^ 2 ≤ V) :
    IntegrableOn (fun t => (1 - exp (-t ^ 2 / 2) * |cos (t * a)| ^ ((V - 1) / a ^ 2)) / t ^ 2) (Set.Ioi 0) ∧
      k0 * √V * (1 + 0.00008 * ((V - 1) * a ^ 2 / V ^ 2)) ≤
        (2 / π) * ∫ t in Set.Ioi (0 : ℝ), (1 - exp (-t ^ 2 / 2) * |cos (t * a)| ^ ((V - 1) / a ^ 2)) / t ^ 2 := by
  have a0 : 0 < |a| := abs_pos.2 ha
  have a2 : 0 < a ^ 2 := by positivity
  have V0 : 0 < V := by linarith
  set N := (V - 1) / a ^ 2 with hN
  have hN1 : 1 ≤ N := by rw [hN, le_div_iff₀ a2]; linarith
  have hB : 1 / 4 ≤ 1 / a ^ 2 := by
    have : a ^ 2 ≤ 4 := by rw [← sq_abs]; nlinarith
    gcongr
  have hNB : N + 1 / a ^ 2 = V / a ^ 2 := by rw [hN]; ring
  have hc : ∀ t, |cos (t * a)| = |cos (t * |a|)| := fun t => by
    rcases abs_choice a with h | h <;> rw [h]
    rw [mul_neg, cos_neg]
  set g : ℝ → ℝ := fun x => (1 - exp (-(1 / a ^ 2 * x ^ 2 / 2)) * |cos x| ^ N) / x ^ 2 with hg
  have e : ∀ t, (1 - exp (-t ^ 2 / 2) * |cos (t * a)| ^ N) / t ^ 2 = a ^ 2 * g (t * |a|) := fun t => by
    simp only [hg]
    rw [hc, mul_pow, sq_abs, show 1 / a ^ 2 * (t ^ 2 * a ^ 2) / 2 = t ^ 2 / 2 by field_simp, neg_div, mul_comm (t ^ 2) (a ^ 2), ← mul_div_assoc, mul_div_mul_left _ _ a2.ne']
  have gi : IntegrableOn g (Set.Ioi 0) := one_integrable (by positivity) hN1
  have h := one_gain hB hN1 (by rw [hNB, le_div_iff₀ a2]; exact hV)
  simp only [e]
  constructor
  · exact ((integrableOn_Ioi_comp_mul_right_iff g 0 a0).2 (by rwa [zero_mul])).const_mul _
  · have h2 := integral_comp_mul_right_Ioi g 0 a0
    rw [zero_mul] at h2
    rw [integral_const_mul, h2, smul_eq_mul]
    have h3 := mul_le_mul_of_nonneg_left h a0.le
    refine le_trans (le_of_eq ?_) (h3.trans (le_of_eq ?_))
    · rw [hNB, sqrt_div V0.le, sqrt_sq_eq_abs, hN]; field_simp
    · change |a| * (2 / π * ∫ x in Set.Ioi (0 : ℝ), g x) = _
      rw [← sq_abs a]; field_simp

/-- All coordinates. -/
theorem head_gain {ι : Type*} (S : Finset ι) (c : ι → ℝ) {V : ℝ} (hV : V = 1 + ∑ i ∈ S, c i ^ 2) (h2 : ∀ i ∈ S, |c i| ≤ 2)
    (h3 : ∀ i ∈ S, 1.57 * c i ^ 2 ≤ V) (hi : IntegrableOn (fun t => (1 - exp (-t ^ 2 / 2) * ∏ i ∈ S, cos (t * c i)) / t ^ 2) (Set.Ioi 0)) :
    k0 * √V * (1 + 0.00008 * ∑ i ∈ S, c i ^ 4 / V ^ 2) ≤
      (2 / π) * ∫ t in Set.Ioi (0 : ℝ), (1 - exp (-t ^ 2 / 2) * ∏ i ∈ S, cos (t * c i)) / t ^ 2 := by
  have H0 : 0 ≤ ∑ i ∈ S, c i ^ 2 := sum_nonneg fun i _ => sq_nonneg _
  rcases H0.eq_or_lt with h | h
  · have hz : ∀ i ∈ S, c i = 0 := fun i hi => by
      have := (sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (c i)).1 h.symm i hi
      exact pow_eq_zero_iff two_ne_zero |>.1 this
    have h4 : ∑ i ∈ S, c i ^ 4 / V ^ 2 = 0 := sum_eq_zero fun i hi => by rw [hz i hi]; simp
    have h5 : ∀ t, ∏ i ∈ S, cos (t * c i) = 1 := fun t => prod_eq_one fun i hi => by rw [hz i hi]; simp
    have h6 := (gauss_moment one_pos).2
    have h7 : V = 1 := by rw [hV, ← h, add_zero]
    have h8 : ∫ t in Set.Ioi (0 : ℝ), (1 - exp (-t ^ 2 / 2) * ∏ i ∈ S, cos (t * c i)) / t ^ 2 = ∫ x in Set.Ioi (0 : ℝ), (1 - exp (-(1 * x ^ 2 / 2))) / x ^ 2 :=
      setIntegral_congr_fun measurableSet_Ioi fun t _ => by simp only [h5, mul_one, one_mul, neg_div]
    rw [h4, h8, h6, h7]; simp
  set H := ∑ i ∈ S, c i ^ 2 with hH
  have hVH : V - 1 = H := by rw [hV]; ring
  have V0 : 0 < V := by linarith
  set w : ι → ℝ := fun i => c i ^ 2 / H with hw
  have w0 : ∀ i, 0 ≤ w i := fun i => by positivity
  have w1 : ∑ i ∈ S, w i = 1 := by rw [← sum_div, div_self h.ne']
  set z : ι → ℝ → ℝ := fun i t => |cos (t * c i)| ^ ((V - 1) / c i ^ 2) with hz
  have z0 : ∀ i t, 0 ≤ z i t := fun i t => rpow_nonneg (abs_nonneg _) _
  have one : ∀ i ∈ S, c i ≠ 0 → IntegrableOn (fun t => (1 - exp (-t ^ 2 / 2) * z i t) / t ^ 2) (Set.Ioi 0) ∧
      k0 * √V * (1 + 0.00008 * ((V - 1) * c i ^ 2 / V ^ 2)) ≤ (2 / π) * ∫ t in Set.Ioi (0 : ℝ), (1 - exp (-t ^ 2 / 2) * z i t) / t ^ 2 := fun i hi h0 => one_gain' h0 (h2 i hi) (by
    rw [hV]; have := single_le_sum (f := fun i => c i ^ 2) (fun _ _ => sq_nonneg _) hi; linarith) (h3 i hi)
  have hprod : ∀ t, ∏ i ∈ S, cos (t * c i) ≤ ∑ i ∈ S, w i * z i t := fun t => by
    refine (le_abs_self _).trans ?_
    rw [abs_prod]
    refine le_trans (le_of_eq (prod_congr rfl fun i _ => ?_)) (geom_mean_le_arith_mean_weighted S w (fun i => z i t) (fun i _ => w0 i) w1 fun i _ => z0 i t)
    simp only [hz, hw]
    rcases eq_or_ne (c i) 0 with h0 | h0
    · simp [h0]
    · rw [← rpow_mul (abs_nonneg _), hVH, show H / c i ^ 2 * (c i ^ 2 / H) = 1 by field_simp, rpow_one]
  have ji : ∀ i ∈ S, IntegrableOn (fun t => w i * ((1 - exp (-t ^ 2 / 2) * z i t) / t ^ 2)) (Set.Ioi 0) := fun i hi => by
    rcases eq_or_ne (c i) 0 with h0 | h0
    · simp [hw, h0]
    · exact (one i hi h0).1.const_mul _
  have hpt : ∀ t ∈ Set.Ioi (0 : ℝ), ∑ i ∈ S, w i * ((1 - exp (-t ^ 2 / 2) * z i t) / t ^ 2) ≤ (1 - exp (-t ^ 2 / 2) * ∏ i ∈ S, cos (t * c i)) / t ^ 2 := fun t _ => by
    have e : ∑ i ∈ S, w i * ((1 - exp (-t ^ 2 / 2) * z i t) / t ^ 2) = (1 - exp (-t ^ 2 / 2) * ∑ i ∈ S, w i * z i t) / t ^ 2 := by
      rw [mul_sum]; nth_rw 2 [← w1]
      rw [← sum_sub_distrib, sum_div]; exact sum_congr rfl fun i _ => by ring
    rw [e]
    have := mul_le_mul_of_nonneg_left (hprod t) (exp_pos (-t ^ 2 / 2)).le
    gcongr
  have key := setIntegral_mono_on (integrable_finsetSum S ji) hi measurableSet_Ioi hpt
  rw [integral_finsetSum S ji] at key
  refine le_trans ?_ (mul_le_mul_of_nonneg_left key (show 0 ≤ 2 / π by positivity))
  calc _ = ∑ i ∈ S, w i * (k0 * √V * (1 + 0.00008 * ((V - 1) * c i ^ 2 / V ^ 2))) := by
        have e : ∀ i ∈ S, w i * (k0 * √V * (1 + 0.00008 * ((V - 1) * c i ^ 2 / V ^ 2))) = k0 * √V * (w i + 0.00008 * (c i ^ 4 / V ^ 2)) := fun i _ => by
          simp only [hw]; rw [hVH]; field_simp
        rw [sum_congr rfl e, ← mul_sum (f := fun i => w i + 0.00008 * (c i ^ 4 / V ^ 2)), sum_add_distrib, w1, ← mul_sum]
    _ ≤ ∑ i ∈ S, 2 / π * ∫ t in Set.Ioi (0 : ℝ), w i * ((1 - exp (-t ^ 2 / 2) * z i t) / t ^ 2) := sum_le_sum fun i hi => by
        rw [integral_const_mul, mul_left_comm (2 / π)]
        rcases eq_or_ne (c i) 0 with h0 | h0
        · simp [hw, h0]
        · exact mul_le_mul_of_nonneg_left (one i hi h0).2 (w0 i)
    _ = _ := (mul_sum _ _ _).symm

end Halfspace
