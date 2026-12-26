import Half.Threshold

/-! # The low frequencies and an explicit upper bound for the tail -/

namespace Halfspace.X
open Real Finset MeasureTheory Filter

variable {n : ℕ}

lemma k0_lower : 0.797 ≤ k0 := by
  rw [k0, le_sqrt (by norm_num) (by positivity), le_div_iff₀ pi_pos]
  linarith [pi_lt_d4]

lemma k0_upper : k0 ^ 2 ≤ 0.637 := by
  rw [k0_sq, div_le_iff₀ pi_pos]
  linarith [pi_gt_d2]

lemma tail_integrable (a : Fin n → ℝ) {c T : ℝ} (hc : 0 ≤ c) (ht : 0 < T) :
    IntegrableOn (fun t => exp (-c * D a t ^ 2) / t ^ 2) (Set.Ioi T) := by
  have hD := continuous_D a
  exact div_sq_integrable_Ioi (by fun_prop) (fun t => by
    rw [abs_of_pos (exp_pos _), exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)) ht

/-- Before the first possible resonance, use the pointwise distance bound.
After that time use the average distance bound. -/
theorem tail_eighth (a : Fin n → ℝ) (ha : ∑ i, a i ^ 2 = 1) {A : ℝ}
    (hA : 0 < A) (hd : ∀ i, |a i| ≤ A) (hsmall : A ≤ 0.0002)
    (h4 : A ^ 4 ≤ ∑ i, a i ^ 4) (h2 : ∑ i, a i ^ 4 ≤ A ^ 2) :
    ∫ t in Set.Ioi (1 / A), exp (-(1 / 8) * D a t ^ 2) / t ^ 2 ≤ 16 * ∑ i, a i ^ 4 := by
  set β := ∑ i, a i ^ 4
  have hb : 0 < β := (by positivity : 0 < A ^ 4).trans_le h4
  have hs := sqrt_pos.2 hb
  have e := sq_sqrt hb.le
  have hT : 0 < 1 / A := by positivity
  have hU : 0 < 1 / √β := by positivity
  have hTU := one_div_le_one_div_of_le hs ((sqrt_le_left hA.le).2 h2)
  have hi := tail_integrable a (by norm_num : (0 : ℝ) ≤ 1 / 8) hT
  have hj := hi.mono_set (show Set.Ioc (1 / A) (1 / √β) ⊆ Set.Ioi (1 / A) from fun _ h => h.1)
  have hk := hi.mono_set (Set.Ioi_subset_Ioi hTU)
  have split := setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hj hk
  rw [Set.Ioc_union_Ioi_eq_Ioi hTU] at split
  rw [split, integral_Ioc_eq_integral_Ioo]
  have ji := hj.mono_set Set.Ioo_subset_Ioc_self
  have hpt : ∀ t ∈ Set.Ioo (1 / A) (1 / √β),
      exp (-(1 / 8) * D a t ^ 2) / t ^ 2 ≤ 2048 * A ^ 4 * (1 / t ^ 2) := by
    intro t ht
    have ht0 := hT.trans ht.1
    rw [mul_one_div]
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
    have h := ht.2
    have hl : 1 / (2 * A) ≤ D a t := by
      by_contra! hD
      have bad := first_resonance a ha hd ht.1.le (by field_simp; norm_num) hD.le
      have htb : t * √β < 1 := (lt_div_iff₀ hs).1 h
      change 1 ≤ t ^ 2 * β at bad
      rw [← e, ← mul_pow] at bad
      nlinarith [mul_pos ht0 hs]
    have h1 := exp_ge_sq (show 0 ≤ 1 / (32 * A ^ 2) by positivity)
    calc _ ≤ exp (-(1 / (32 * A ^ 2))) := by
            apply exp_le_exp.2
            rw [show 1 / (32 * A ^ 2) = (1 / (2 * A)) ^ 2 / 8 by field_simp; norm_num]
            linarith [pow_le_pow_left₀ (by positivity) hl 2]
      _ ≤ _ := by
        rw [exp_neg, inv_le_comm₀ (exp_pos _) (by positivity)]
        refine le_trans (le_of_eq ?_) h1
        field_simp; norm_num
  have sub : Set.Ioo (1 / A) (1 / √β) ⊆ Set.Ioi (1 / A) := fun _ h => h.1
  have ig : IntegrableOn (fun t => 2048 * A ^ 4 * (1 / t ^ 2)) (Set.Ioi (1 / A)) := (inv_sq_integrable hT).const_mul (2048 * A ^ 4)
  have near := (setIntegral_mono_on ji (ig.mono_set sub) measurableSet_Ioo hpt).trans
    (setIntegral_mono_set ig (Eventually.of_forall fun t => by positivity) (Eventually.of_forall sub))
  rw [integral_const_mul, inv_sq_int hT, one_div_one_div] at near
  have far := tail_D a ha (by norm_num : (0 : ℝ) < 1 / 8) hU
  change _ ≤ √(π / (1 / 8)) * (1 / (1 / √β) ^ 2 + 2 * √β / (1 / √β)) at far
  rw [show 1 / (1 / √β) ^ 2 + 2 * √β / (1 / √β) = 3 * β by
    field_simp; nlinarith] at far
  have hc : √(π / (1 / 8)) ≤ 5.1 := by rw [sqrt_le_left (by norm_num)]; linarith [pi_lt_d2]
  refine (add_le_add near far).trans ?_
  have ha4 : 2048 * A ^ 4 * A ≤ 2048 * β * 0.0002 := by gcongr
  have hfar := mul_le_mul_of_nonneg_right hc (show 0 ≤ 3 * β by positivity)
  linarith

/-- The gain left over after removing a tail of size at most 0.102 times the fourth sum. -/
theorem far_gain (a : Fin n → ℝ) (ha : ∑ i, a i ^ 2 = 1) {A : ℝ}
    (hA : 0 < A) (hd : ∀ i, |a i| ≤ A) (hsmall : A ≤ 0.0002)
    (h2 : ∑ i, a i ^ 4 ≤ A ^ 2)
    (ht : ∫ t in Set.Ioi (1 / A), exp (-(D a t) ^ 2 / 2) / t ^ 2 ≤ 0.102 * ∑ i, a i ^ 4) :
    2 / π + 1 / 10 ^ 7 * ∑ i, a i ^ 4 ≤ W a := by
  have h := low_moment a ha hA hd
  have h6 := gm6 one_pos
  simp only [gauss_form, sqrt_one, one_mul, one_pow, div_one] at h6
  rw [h6, ← k0_sq] at h
  set β := ∑ i, a i ^ 4
  have hb : 0 ≤ β := sum_nonneg fun i _ => by positivity
  have hb1 : β ≤ 0.0001 := h2.trans (by nlinarith)
  have hr : √(π / 2) ≤ 2 := by rw [sqrt_le_left (by norm_num)]; linarith [pi_lt_four]
  have hcost : β ^ 2 / 288 * (15 * √(π / 2)) + β * A +
      (∫ t in Set.Ioi (1 / A), exp (-(D a t) ^ 2 / 2) / t ^ 2) ≤ 0.103 * β := by
    have h1 : β ^ 2 / 288 * (15 * √(π / 2)) ≤ β ^ 2 / 288 * (15 * 2) := by gcongr
    nlinarith
  have hc := (mul_le_mul_of_nonneg_left hcost (sq_nonneg k0)).trans
    (mul_le_mul_of_nonneg_right k0_upper (by positivity))
  have hl : k0 + 0.0001 * β ≤ Ex fun x => |lin a x| := by
    linarith [mul_le_mul_of_nonneg_right k0_lower hb]
  have hk := k0_pos
  refine le_trans ?_ ((pow_le_pow_left₀ (by positivity) hl 2).trans (W_ge_abs a ha))
  rw [← k0_sq]
  nlinarith [mul_le_mul_of_nonneg_right k0_lower hb]

end Halfspace.X
