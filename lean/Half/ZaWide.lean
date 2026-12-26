import Half.ZaLongTail

/-! # If the normalized fourth moment is intermediate, the regular part delays the first return -/

namespace Halfspace.Z.Head
open Real Finset MeasureTheory Filter X
variable {n : ℕ} {a : Fin n → ℝ}

lemma far (ha : ∑ i, a i ^ 2 = 1) (hb : 1 / 10 ^ 14 ≤ ∑ i, a i ^ 4) :
    ∫ t in Set.Ioi (120000000 : ℝ), (∏ i, cos (t * a i)) / t ^ 2 ≤
      0.09 * ∑ i, a i ^ 4 := by
  have ht : (0 : ℝ) < 120000000 := by norm_num
  have hc : (0 : ℝ) < 1 / 2 := by norm_num
  have hi := tail_integrable a hc.le ht
  refine (setIntegral_mono_on (phi_int a ht) hi measurableSet_Ioi ?_).trans ((tail_D a ha hc ht).trans ?_)
  · intro t _
    rw [gauss_form]
    exact div_le_div_of_nonneg_right ((le_abs_self _).trans (abs_prod_cos_le a t)) (sq_nonneg _)
  set β := ∑ i, a i ^ 4
  have hβ : 0 ≤ β := by linarith
  have hr : 1 / 10 ^ 7 ≤ √β := by rw [le_sqrt (by norm_num) hβ]; linarith
  have he := mul_le_mul_of_nonneg_right hr (sqrt_nonneg β)
  rw [mul_self_sqrt hβ] at he
  have hπ : √(π / (1 / 2)) ≤ 2.51 := by rw [sqrt_le_left (by norm_num)]; linarith [pi_lt_d4]
  refine (mul_le_mul_of_nonneg_right hπ (by positivity)).trans ?_
  linarith

lemma mid {t : ℝ} (hd : 15 ≤ D a t) : (∏ i, cos (t * a i)) ≤ 1 / 10 ^ 16 := by
  have hh := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2)
    (by linarith [exp_one_gt_d9] : (2 : ℝ) ≤ exp 1) 60
  rw [← exp_natCast_mul] at hh
  norm_num at hh
  refine ((le_abs_self _).trans (abs_prod_cos_le a t)).trans ?_
  rw [neg_div, exp_neg, one_div, inv_le_inv₀ (exp_pos _) (by positivity)]
  exact le_trans (by linarith : (10 : ℝ) ^ 16 ≤ exp 60) (exp_le_exp.mpr (by nlinarith))

lemma wide_moment (ha : ∑ i, a i ^ 2 = 1)
    (hb : 1 / 10 ^ 14 ≤ ∑ i, a i ^ 4) (hu : ∑ i, a i ^ 4 ≤ 7 / 10 ^ 11)
    (hd : ∀ t : ℝ, 105000 ≤ t → t ≤ 120000000 → 15 ≤ D a t) :
    k0 ≤ Ex fun x => |lin a x| := by
  set β := ∑ i, a i ^ 4
  have hβ : 0 ≤ β := by linarith
  have hmax (i : Fin n) : |a i| ≤ 0.003 := by
    have hi := single_le_sum (f := fun j => a j ^ 4) (fun j _ => by positivity) (mem_univ i)
    by_contra! ht
    have h4 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 0.003) ht.le 4
    rw [← abs_pow, abs_of_nonneg (by positivity)] at h4
    linarith
  have ht : (0 : ℝ) < 1 / 0.003 := by norm_num
  have ht' : (1 : ℝ) / 0.003 ≤ 120000000 := by norm_num
  have hi := phi_int a ht
  have hj := hi.mono_set (show Set.Ioc (1 / 0.003) 120000000 ⊆ Set.Ioi (1 / 0.003) from
    Set.Ioc_subset_Ioi_self)
  have hk := hi.mono_set (Set.Ioi_subset_Ioi ht')
  have hs := setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hj hk
  rw [Set.Ioc_union_Ioi_eq_Ioi ht'] at hs
  have ig : IntegrableOn (fun t : ℝ => 1 / 10 ^ 16 * (1 / t ^ 2)) (Set.Ioi (1 / 0.003)) := (inv_sq_integrable ht).const_mul (1 / 10 ^ 16 : ℝ)
  have sub : Set.Ioc (1 / 0.003) 120000000 ⊆ Set.Ioi ((1 : ℝ) / 0.003) := Set.Ioc_subset_Ioi_self
  have him := (setIntegral_mono_on hj (ig.mono_set sub) measurableSet_Ioc
    (fun t ht0 => by
      rw [mul_one_div]
      apply div_le_div_of_nonneg_right _ (sq_nonneg t)
      apply mid
      rcases le_total 105000 t with ht1 | ht1
      · exact hd t ht1 ht0.2
      by_contra! hD
      have h := first_resonance a ha hmax ht0.1.le (by norm_num) hD.le
      have h1 := mul_le_mul (pow_le_pow_left₀ (ht.trans ht0.1).le ht1 2) hu hβ (by positivity)
      linarith)).trans (setIntegral_mono_set ig (Eventually.of_forall fun t => by positivity)
        (Eventually.of_forall sub))
  rw [integral_const_mul, inv_sq_int ht] at him
  have hm := signed_moment a ha (by norm_num) hmax
  have h6 := gm6 one_pos
  simp only [gauss_form, sqrt_one, one_mul, one_pow, div_one] at h6
  rw [h6, ← k0_sq, hs] at hm
  have hr : √(π / 2) ≤ 2 := by rw [sqrt_le_left (by norm_num)]; linarith [pi_lt_four]
  have hcost : β ^ 2 / 288 * (15 * √(π / 2)) +
      ((∫ t in Set.Ioc (1 / 0.003) 120000000, (∏ i, cos (t * a i)) / t ^ 2) +
        ∫ t in Set.Ioi 120000000, (∏ i, cos (t * a i)) / t ^ 2) ≤ 0.1 * β := by
    have h1 : β ^ 2 / 288 * (15 * √(π / 2)) ≤ β ^ 2 / 288 * (15 * 2) := by gcongr
    linarith only [h1,him,far ha hb,mul_le_mul_of_nonneg_right hu hβ,hb]
  have hs' := (mul_le_mul_of_nonneg_left hcost (sq_nonneg k0)).trans
    (mul_le_mul_of_nonneg_right k0_upper (by positivity))
  linarith only [hm, hs', mul_le_mul_of_nonneg_right k0_lower hβ, hβ]

lemma regular_phase {x u : ℝ} (hx : |x| ≤ 1 / 45000000) (hl : 15 ≤ u) (hh : u ≤ 120000000) :
    15 * |x| ≤ dpi (u * x) := by
  have h1 : 15 * |x| ≤ |u * x| := by
    rw [abs_mul, abs_of_pos (by linarith : 0 < u)]
    gcongr
  unfold dpi
  generalize round (u * x / π) = j
  rcases eq_or_ne j 0 with rfl | hj
  · simpa using h1
  have h2 := abs_sub_abs_le_abs_sub (π * j) (u * x)
  rw [abs_sub_comm, abs_mul, abs_of_pos pi_pos, abs_mul, abs_of_pos (by linarith : 0 < u)] at h2
  have hj' : (1 : ℝ) ≤ |(j : ℝ)| := by exact_mod_cast Int.one_le_abs hj
  linarith [mul_le_mul_of_nonneg_left hj' pi_pos.le, pi_gt_three,
    mul_le_mul hh hx (abs_nonneg _) (by norm_num)]

end Halfspace.Z.Head
