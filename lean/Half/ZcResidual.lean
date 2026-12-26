import Half.ZaSelect

/-! # A signed tail for the first absolute moment -/

namespace Halfspace.Z
open Real Finset MeasureTheory Filter X

variable {n : ℕ} {a : Fin n → ℝ} {e : Fin n} {A : ℝ}

/-- Retain the signed product in the tail. The two polynomial correction
terms are bounded together there, since x - x²/2 ≤ 1. -/
theorem signed_moment (a : Fin n → ℝ) (ha : ∑ i, a i ^ 2 = 1) {δ : ℝ}
    (hδ : 0 < δ) (hd : ∀ i, |a i| ≤ δ) :
    k0 * (1 + (∑ i, a i ^ 4) / 12) - (2 / π) *
      ((∑ i, a i ^ 4) ^ 2 / 288 * (∫ t in Set.Ioi 0, t ^ 6 * exp (-t ^ 2 / 2))
      + ∫ t in Set.Ioi (1 / δ), (∏ i, cos (t * a i)) / t ^ 2) ≤ Ex fun x => |lin a x| := by
  set β := ∑ i, a i ^ 4 with hβ
  have β0 : 0 ≤ β := sum_nonneg fun i _ => by positivity
  have T0 : 0 < 1 / δ := by positivity
  set A6 := ∫ t in Set.Ioi 0, t ^ 6 * exp (-t ^ 2 / 2)
  have i3 : IntegrableOn (Set.indicator (Set.Ioi (1 / δ))
      fun t => (∏ i, cos (t * a i)) / t ^ 2) (Set.Ioi 0) :=
    ((phi_int a T0).integrable_indicator measurableSet_Ioi).integrableOn
  have i4 : IntegrableOn (fun t => β / 12 * (t ^ 2 * exp (-t ^ 2 / 2)) - β ^ 2 / 288 * (t ^ 6 * exp (-t ^ 2 / 2))) (Set.Ioi 0) :=
    ((pow_gauss_integrable 2).const_mul _).sub ((pow_gauss_integrable 6).const_mul _)
  have key := setIntegral_mono_on (i4.sub i3) ((moment_integrable a 0).sub one_sub_gauss_integrable) measurableSet_Ioi fun t ht => (by
    have ht : 0 < t := ht
    have t2 : 0 < t ^ 2 := by positivity
    have G0 := exp_pos (-t ^ 2 / 2)
    simp only [Pi.sub_apply, mul_zero, cos_zero, one_mul]
    rw [div_sub_div_same, show 1 - ∏ i, cos (t * a i) - (1 - exp (-t ^ 2 / 2)) = exp (-t ^ 2 / 2) - ∏ i, cos (t * a i) by ring, le_div_iff₀ t2]
    by_cases h : 1 / δ < t
    · rw [Set.indicator_of_mem (Set.mem_Ioi.2 h)]
      have h1 := mul_nonneg (sq_nonneg (t^4 * β / 12 - 1)) G0.le
      rw [sub_mul,div_mul_cancel₀ _ t2.ne']
      linarith only [h1,G0]
    · rw [Set.indicator_of_notMem (by simpa using h), sub_zero]
      push Not at h
      have h1 := prod_cos_le a ha (t := t) fun i => by
        rw [abs_mul, abs_of_pos ht]
        calc _ ≤ 1 / δ * δ := mul_le_mul h (hd i) (abs_nonneg _) (by positivity)
          _ = 1 := by field_simp
      have h2 : exp (-(t ^ 4 * β) / 12) ≤ 1 - t ^ 4 * β / 12 + (t ^ 4 * β / 12) ^ 2 / 2 := by
        have h0 : 0 ≤ t ^ 4 * β / 12 := by positivity
        have := quadratic_le_exp_of_nonneg h0
        rw [neg_div, exp_neg, inv_le_comm₀ (exp_pos _) (by nlinarith [sq_nonneg (t ^ 4 * β / 12 - 1)])]
        refine le_trans ?_ this
        rw [inv_le_iff_one_le_mul₀ (by nlinarith [sq_nonneg (t ^ 4 * β / 12 - 1)])]
        nlinarith [sq_nonneg ((t ^ 4 * β / 12) ^ 2)]
      have h3 := mul_le_mul_of_nonneg_left h2 G0.le
      rw [← hβ] at h1
      nlinarith)
  simp only [Pi.sub_apply] at key
  rw [integral_sub i4 i3, integral_sub ((pow_gauss_integrable 2).const_mul _) ((pow_gauss_integrable 6).const_mul _), integral_const_mul, integral_const_mul,
    sq_gauss_int, integral_sub (moment_integrable a 0) one_sub_gauss_integrable, setIntegral_indicator measurableSet_Ioi,
    show Set.Ioi (0 : ℝ) ∩ Set.Ioi (1 / δ) = Set.Ioi (1 / δ) from Set.inter_eq_right.2 fun t ht => T0.trans ht] at key
  have h1 := moment_eq a 0
  simp only [add_zero] at h1
  have hk : (2 / π) * √(π / 2) = k0 := by rw [k0_eq_int, one_sub_gauss_int]
  rw [h1]
  have h2 := mul_le_mul_of_nonneg_left key (show 0 ≤ 2 / π by positivity)
  rw [mul_sub, mul_sub (2 / π) _ (∫ t in Set.Ioi 0, (1 - exp (-t ^ 2 / 2)) / t ^ 2), ← k0_eq_int] at h2
  have e : 2 / π * (β / 12 * √(π / 2) - β ^ 2 / 288 * A6) = k0 * (β / 12) - 2 / π * (β ^ 2 / 288 * A6) := by rw [← hk]; ring
  rw [e] at h2
  linarith


/-- Through 3000 the ordinary coordinates still lie in the first period. -/
lemma Normal.before (h : Normal a e) (hA : 0 < A) (hs : A ≤ 0.074)
    {t : ℝ} (ht : 1/A < t) (ht' : t ≤ max 3000 (1/A)) :
    ∏ i, cos (t * a i) ≤ 0.0001 * A^4 := by
  have ht₀ : 0 < t := (by positivity : 0 < 1/A).trans ht
  have ht₁ : t ≤ 3000 := (le_max_iff.mp ht').resolve_right ht.not_ge
  have hh := h.ordinary_dist ht₀.le le_rfl (by linarith [pi_gt_three])
  refine ((le_abs_self _).trans (abs_prod_cos_le a t)).trans ?_
  have h₁ : 0.49 / A^2 ≤ (D a t)^2/2 := by
    have h₂ := pow_le_pow_left₀ (by positivity) ht.le 2
    rw [div_pow,one_pow] at h₂
    rw [show (0.49:ℝ)/A^2 = 0.49*(1/A^2) by ring]
    linarith only [h₂,hh,sq_nonneg t]
  refine (exp_le_exp.mpr (show -(D a t)^2/2 ≤ -(0.49/A^2) by linarith only [h₁])).trans ?_
  rw [exp_neg,inv_le_comm₀ (exp_pos _) (by positivity)]
  refine le_trans ?_ (pow_div_factorial_le_exp (0.49/A^2) (by positivity) 6)
  norm_num [Nat.factorial]
  field_simp
  linarith only [pow_le_pow_left₀ hA.le hs 8]

lemma Normal.signed_tail (h : Normal a e) (hA : 0 < A) (hd : ∀ i, |a i| ≤ A)
    (hs : A ≤ 0.074) (h4 : A ^ 4 ≤ ∑ i, a i ^ 4) (h2 : ∑ i, a i ^ 4 ≤ A ^ 2)
    (ht : Small a (max 3000 (1 / A))) :
    ∫ t in Set.Ioi (1 / A), (∏ i, cos (t * a i)) / t ^ 2 ≤ 0.1032 * ∑ i, a i ^ 4 := by
  set T := max 3000 (1 / A)
  set β := ∑ i, a i ^ 4
  have hb : 0 ≤ β := sum_nonneg fun i _ => by positivity
  have h₀ : 0 < 1/A := by positivity
  have hT : 1 / A ≤ T := le_max_right _ _
  have hi := phi_int a h₀
  have hj := hi.mono_set (show Set.Ioc (1/A) T ⊆ Set.Ioi (1/A) from Set.Ioc_subset_Ioi_self)
  have hk := hi.mono_set (Set.Ioi_subset_Ioi hT)
  have split := setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hj hk
  rw [Set.Ioc_union_Ioi_eq_Ioi hT] at split
  have ig : IntegrableOn (fun t => 0.0001 * β * (1/t^2)) (Set.Ioi (1/A)) :=
    (inv_sq_integrable h₀).const_mul _
  have sub : Set.Ioc (1/A) T ⊆ Set.Ioi (1/A) := Set.Ioc_subset_Ioi_self
  have near := (setIntegral_mono_on hj (ig.mono_set sub) measurableSet_Ioc
    (fun t ht => by
      rw [mul_one_div]
      exact div_le_div_of_nonneg_right
        ((h.before hA hs ht.1 ht.2).trans (mul_le_mul_of_nonneg_left h4 (by norm_num))) (sq_nonneg _))).trans
    (setIntegral_mono_set ig (Eventually.of_forall fun t => by positivity) (Eventually.of_forall sub))
  rw [integral_const_mul,inv_sq_int h₀,one_div_one_div] at near
  have iD := tail_integrable a (by norm_num : (0:ℝ) ≤ 1/8) h₀
  have iD' := iD.mono_set (Set.Ioi_subset_Ioi hT)
  have far := (setIntegral_mono_set iD (Eventually.of_forall fun t => by positivity)
    (Eventually.of_forall (Set.Ioi_subset_Ioi hT))).trans (Z.tail_eighth a h.unit hA hd h4 h2)
  have hsqrt : √(π / (1/8)) ≤ 5.1 := by
    rw [sqrt_le_left (by norm_num)]
    linarith [pi_lt_d2]
  have hc : 2048 * A + 3 * √(π / (1/8)) ≤ 168 := by linarith
  change ∫ t in Set.Ioi T, residual a t ≤ 0.103 * β at ht
  unfold residual at ht
  rw [integral_sub hk (iD'.const_mul _),integral_const_mul] at ht
  rw [split]
  linarith only [ht,near,far,mul_le_mul_of_nonneg_right hc hb,mul_le_mul_of_nonneg_right hs hb,hb]

theorem residual_gain (h : Normal a e) (hA : 0 < A) (hd : ∀ i, a i ≤ A)
    (hs : A ≤ 0.074) (h4 : A ^ 4 ≤ ∑ i, a i ^ 4) (h2 : ∑ i, a i ^ 4 ≤ A ^ 2)
    (ht : Small a (max 3000 (1 / A))) : 2 / π + 1 / 10 ^ 7 * ∑ i, a i ^ 4 ≤ W a := by
  have hd' (i) : |a i| ≤ A := by rw [abs_of_nonneg (h.nn i)]; exact hd i
  have ht' := h.signed_tail hA hd' hs h4 h2 ht
  have hm := signed_moment a h.unit hA hd'
  have h6 := gm6 one_pos
  simp only [gauss_form, sqrt_one, one_mul, one_pow, div_one] at h6
  rw [h6, ← k0_sq] at hm
  set β := ∑ i, a i ^ 4
  have hb : 0 ≤ β := sum_nonneg fun i _ => by positivity
  have hb1 : β ≤ 0.000031 := h.fourth
  have hr : √(π / 2) ≤ 2 := by rw [sqrt_le_left (by norm_num)]; linarith [pi_lt_four]
  have hcost : β ^ 2 / 288 * (15 * √(π / 2)) +
      (∫ t in Set.Ioi (1 / A), (∏ i, cos (t * a i)) / t ^ 2) ≤ 0.1033 * β := by
    have h1 : β ^ 2 / 288 * (15 * √(π / 2)) ≤ β ^ 2 / 288 * (15 * 2) := by gcongr
    linarith only [h1,ht',mul_le_mul_of_nonneg_right hb1 hb,hb]
  have hc := (mul_le_mul_of_nonneg_left hcost (sq_nonneg k0)).trans
    (mul_le_mul_of_nonneg_right k0_upper (by positivity))
  have hl : k0 + 0.0001 * β ≤ Ex fun x => |lin a x| := by
    linarith only [hm,hc,mul_le_mul_of_nonneg_right k0_lower hb,hb]
  have hk := k0_pos
  refine le_trans ?_ ((pow_le_pow_left₀ (by positivity) hl 2).trans (W_ge_abs a h.unit))
  rw [← k0_sq]
  nlinarith [mul_le_mul_of_nonneg_right k0_lower hb]

end Halfspace.Z
