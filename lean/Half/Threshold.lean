import Half.Main
import Half.QFun
import Half.Moment

/-! # Halfspaces with any threshold -/

namespace Halfspace

open Real MeasureTheory Finset Filter

/-! ### The mean of `|a.x + s|` -/

lemma gauss_form (t : ℝ) : exp (-(1 / 2) * t ^ 2) = exp (-t ^ 2 / 2) := by congr 1; ring

theorem mean_shift {n : ℕ} (a : Fin n → ℝ) (h1 : ∑ i, a i ^ 2 = 1) {δ : ℝ} (hd : ∀ i, |a i| ≤ δ) (hδ : δ ≤ 1) (s : ℝ) :
    |Ex (fun x => |lin a x + s|) - Q s| ≤ 3 * δ := by
  have hδ0 : 0 < δ := by
    by_contra h
    have : ∀ i, a i = 0 := fun i => abs_eq_zero.1 (le_antisymm ((hd i).trans (not_lt.1 h)) (abs_nonneg _))
    simp [this] at h1
  have hT : 0 < 1 / δ := by positivity
  have h4 : ∑ i, a i ^ 4 ≤ δ ^ 2 := by
    calc _ ≤ ∑ i, δ ^ 2 * a i ^ 2 := by
          refine sum_le_sum fun i _ => ?_
          have : a i ^ 2 ≤ δ ^ 2 := by rw [← sq_abs]; have := hd i; gcongr
          nlinarith [sq_nonneg (a i)]
      _ = _ := by rw [← mul_sum, h1, mul_one]
  have i1 := moment_integrable a s
  have i2 := Q_integrable s
  have hpt : ∀ t ∈ Set.Ioi (0 : ℝ), |(1 - cos (t * s) * ∏ i, cos (t * a i)) / t ^ 2 - (1 - cos (t * s) * exp (-t ^ 2 / 2)) / t ^ 2|
      ≤ δ ^ 2 / 6 * (t ^ 2 * exp (-t ^ 2 / 2)) + (Set.Ioi (1 / δ)).indicator (fun t => 2 * (1 / t ^ 2)) t := fun t (ht : 0 < t) => by
    have e : (1 - cos (t * s) * ∏ i, cos (t * a i)) / t ^ 2 - (1 - cos (t * s) * exp (-t ^ 2 / 2)) / t ^ 2
        = -(cos (t * s) * (∏ i, cos (t * a i) - exp (-t ^ 2 / 2))) / t ^ 2 := by ring
    have h5 : |cos (t * s) * (∏ i, cos (t * a i) - exp (-t ^ 2 / 2))| ≤ |∏ i, cos (t * a i) - exp (-t ^ 2 / 2)| := by
      rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _)
    rw [e, abs_div, abs_neg, abs_of_pos (by positivity : 0 < t ^ 2)]
    have hG := exp_pos (-t ^ 2 / 2)
    by_cases htT : t ∈ Set.Ioi (1 / δ)
    · rw [Set.indicator_of_mem htT]
      have h6 : |∏ i, cos (t * a i) - exp (-t ^ 2 / 2)| ≤ 2 := by
        refine (abs_sub _ _).trans ?_
        have h7 : |∏ i, cos (t * a i)| ≤ 1 := by
          rw [abs_prod]; exact prod_le_one₀ (fun i _ => abs_nonneg _) fun i _ => abs_cos_le_one _
        have h8 : exp (-t ^ 2 / 2) ≤ 1 := exp_le_one_iff.2 (by nlinarith [sq_nonneg t])
        rw [abs_of_pos hG]; linarith
      have h9 : 0 ≤ δ ^ 2 / 6 * (t ^ 2 * exp (-t ^ 2 / 2)) := by positivity
      have : |cos (t * s) * (∏ i, cos (t * a i) - exp (-t ^ 2 / 2))| / t ^ 2 ≤ 2 / t ^ 2 := by gcongr; exact h5.trans h6
      calc _ ≤ 2 / t ^ 2 := this
        _ ≤ _ := by rw [mul_one_div]; linarith
    · rw [Set.indicator_of_notMem htT, add_zero]
      have hta : ∀ i, |t * a i| ≤ 1 := fun i => by
        rw [abs_mul, abs_of_pos ht]
        calc _ ≤ 1 / δ * δ := mul_le_mul (not_lt.1 htT) (hd i) (abs_nonneg _) hT.le
          _ = 1 := by field_simp
      have h6 := near_diff_le a h1 rfl hta
      rw [gauss_form] at h6
      rw [div_le_iff₀ (by positivity)]
      refine (h5.trans h6).trans ?_
      calc _ ≤ exp (-t ^ 2 / 2) * (δ ^ 2 * t ^ 4 / 6) := by gcongr
        _ = _ := by ring
  have g2 : IntegrableOn (fun t : ℝ => t ^ 2 * exp (-t ^ 2 / 2)) (Set.Ioi 0) := by simpa only [gauss_form] using gm_int one_pos 2
  have hi := (inv_sq_integrable hT).const_mul 2
  have hsub : Set.Ioi (1 / δ) ⊆ Set.Ioi (0 : ℝ) := Set.Ioi_subset_Ioi hT.le
  have j1 : IntegrableOn (fun t : ℝ => δ ^ 2 / 6 * (t ^ 2 * exp (-t ^ 2 / 2))) (Set.Ioi 0) := g2.const_mul _
  have j2 : IntegrableOn ((Set.Ioi (1 / δ)).indicator fun t : ℝ => 2 * (1 / t ^ 2)) (Set.Ioi 0) :=
    ((integrable_indicator_iff measurableSet_Ioi).2 hi).integrableOn
  have j3 : IntegrableOn (fun t : ℝ => δ ^ 2 / 6 * (t ^ 2 * exp (-t ^ 2 / 2)) + (Set.Ioi (1 / δ)).indicator (fun t => 2 * (1 / t ^ 2)) t) (Set.Ioi 0) := j1.add j2
  have m2 := gm2 one_pos
  simp only [gauss_form, sqrt_one, one_mul, div_one] at m2
  rw [moment_eq, Q, ← mul_sub, ← integral_sub i1 i2, abs_mul, abs_of_pos (by positivity : 0 < 2 / π)]
  have hle : |∫ t in Set.Ioi (0 : ℝ), ((1 - cos (t * s) * ∏ i, cos (t * a i)) / t ^ 2 - (1 - cos (t * s) * exp (-t ^ 2 / 2)) / t ^ 2)|
      ≤ δ ^ 2 / 6 * √(π / 2) + 2 * δ := by
    refine abs_integral_le_integral_abs.trans ((setIntegral_mono_on (i1.sub i2).abs j3 measurableSet_Ioi hpt).trans (le_of_eq ?_))
    rw [integral_add j1 j2, integral_const_mul, m2, setIntegral_indicator measurableSet_Ioi, Set.inter_eq_self_of_subset_right hsub,
      integral_const_mul, inv_sq_int hT]
    field_simp
  have h7 : √(π / 2) ≤ 2 := by rw [sqrt_le_left (by norm_num)]; linarith [pi_lt_four]
  have h8 : 2 / π ≤ 1 := by rw [div_le_one pi_pos]; linarith [pi_gt_three]
  calc _ ≤ 1 * (δ ^ 2 / 6 * 2 + 2 * δ) := by gcongr; exact hle.trans (by gcongr)
    _ ≤ _ := by nlinarith

/-! ### One more coordinate -/

/-- The point with all signs changed. -/
def neg {n : ℕ} : Cube n ≃ Cube n := ⟨fun x i => !x i, fun x i => !x i, fun x => by funext i; simp, fun x => by funext i; simp⟩

lemma lin_neg {n : ℕ} (a : Fin n → ℝ) (x : Cube n) : lin a (neg x) = -lin a x := by
  simp only [lin, neg, Equiv.coe_fn_mk, sg_not, mul_neg, sum_neg_distrib]

lemma sg_neg {n : ℕ} (x : Cube n) (i : Fin n) : sg (neg x i) = -sg (x i) := by simp [neg, sg_not]

/-- The threshold is the coefficient of one more coordinate. -/
lemma W_cons {n : ℕ} (a : Fin n → ℝ) (s : ℝ) : W (Fin.cons (-s) a : Fin (n + 1) → ℝ)
    = (Ex fun x => Real.sign (lin a x - s)) ^ 2 + ∑ i, (Ex fun x => Real.sign (lin a x - s) * sg (x i)) ^ 2 := by
  have h1 : ∀ (b : Bool) (x : Cube n), lin (Fin.cons (-s) a : Fin (n + 1) → ℝ) (Fin.cons b x) = -s * sg b + lin a x := fun b x => by
    rw [lin_cons]; simp
  have h2 : ∀ F : Cube n → ℝ, Ex F = Ex fun x => F (neg x) := fun F => (Ex_equiv neg F).symm
  have h3 : ∀ x : Cube n, Real.sign (-s * -1 + lin a (neg x)) = -Real.sign (lin a x - s) := fun x => by
    rw [lin_neg, ← Real.sign_neg]; congr 1; ring
  have hT : sg true = 1 := by simp [sg]
  have hF : sg false = -1 := by simp [sg]
  rw [W, Fin.sum_univ_succ]
  congr 1
  · congr 1
    rw [Ex_succ]
    simp only [h1, Fin.cons_zero, hT, hF]
    rw [Ex_div, Ex_add]
    rw [h2 fun x => Real.sign (-s * -1 + lin a x) * -1]
    simp only [h3]
    have e : ∀ x, Real.sign (-s + lin a x) = Real.sign (lin a x - s) := fun x => by congr 1; ring
    simp only [e, neg_mul_neg, mul_one]; ring
  · refine sum_congr rfl fun i _ => ?_
    congr 1
    rw [Ex_succ]
    simp only [h1, Fin.cons_succ, hT, hF]
    rw [Ex_div, Ex_add]
    rw [h2 fun x => Real.sign (-s * -1 + lin a x) * sg (x i)]
    simp only [h3, sg_neg]
    have e : ∀ x, Real.sign (-s * 1 + lin a x) * sg (x i) = Real.sign (lin a x - s) * sg (x i) := fun x => by congr 2; ring
    simp only [e, neg_mul_neg]; ring

lemma mean_cons {n : ℕ} (a : Fin n → ℝ) (s : ℝ) :
    Ex (fun x => |lin (Fin.cons (-s) a : Fin (n + 1) → ℝ) x|) = Ex fun x => |lin a x + -s| := by
  have h1 : ∀ (b : Bool) (x : Cube n), lin (Fin.cons (-s) a : Fin (n + 1) → ℝ) (Fin.cons b x) = -s * sg b + lin a x := fun b x => by
    rw [lin_cons]; simp
  rw [Ex_succ]
  simp only [h1]
  rw [Ex_div, Ex_add, ← Ex_equiv neg fun x => |-s * sg false + lin a x|]
  have e1 : ∀ x : Cube n, |-s * sg false + lin a (neg x)| = |lin a x + -s| := fun x => by
    rw [lin_neg, ← abs_neg]; congr 1; simp only [sg, Bool.false_eq_true, ite_false]; ring
  have e2 : ∀ x : Cube n, |-s * sg true + lin a x| = |lin a x + -s| := fun x => by congr 1; simp [sg, add_comm]
  simp only [e1, e2]; ring

lemma dot_cons {n : ℕ} (a : Fin n → ℝ) (s : ℝ) :
    dot (Fin.cons (-s) a : Fin (n + 1) → ℝ) (Fin.cons (-s) a) = s ^ 2 + dot a a := by
  rw [dot_succ]; simp; ring

lemma sign_mul_abs' (r : ℝ) : Real.sign r * r = |r| := by
  rcases lt_trichotomy r 0 with h | h | h
  · rw [Real.sign_of_neg h, abs_of_neg h]; ring
  · simp [h]
  · rw [Real.sign_of_pos h, abs_of_pos h, one_mul]

lemma W_ge_mean {n : ℕ} (a : Fin n → ℝ) : (Ex fun x => |lin a x|) ^ 2 / dot a a ≤ W a := by
  have := W_ge a ![a] (by intro p q h; exact absurd (Subsingleton.elim p q) h)
  simpa [sign_mul_abs'] using this

/-- Without ties. -/
lemma threshold_no_ties : ∃ δ > 0, ∀ (n : ℕ) (a : Fin n → ℝ) (s : ℝ), ∑ i, a i ^ 2 = 1 → (∀ i, |a i| ≤ δ) → (∀ x, lin a x ≠ s) →
    2 / π ≤ (Ex fun x => Real.sign (lin a x - s)) ^ 2 + ∑ i, (Ex fun x => Real.sign (lin a x - s) * sg (x i)) ^ 2 := by
  obtain ⟨δ, hδ, c, hc, hreg⟩ := regular_halfspaces
  obtain ⟨c', hc', hQ⟩ := Q_gt hδ
  refine ⟨min (min δ (c' / 3)) 1, by positivity, fun n a s ha hd hs => ?_⟩
  have d1 : ∀ i, |a i| ≤ δ := fun i => (hd i).trans ((min_le_left _ _).trans (min_le_left _ _))
  rw [← W_cons]
  set v : Fin (n + 1) → ℝ := Fin.cons (-s) a with hv
  have hdot : dot v v = 1 + s ^ 2 := by rw [hv, dot_cons, dot_self_eq, ha]; ring
  have h1 : 0 < 1 + s ^ 2 := by positivity
  have hr := sqrt_pos.2 h1
  rcases le_total |s| δ with h | h
  · set r := (√(1 + s ^ 2))⁻¹ with hrd
    have hr0 : 0 < r := by positivity
    have hr1 : r ≤ 1 := inv_le_one_of_one_le₀ (one_le_sqrt.2 (by linarith [sq_nonneg s]))
    rw [← W_smul v hr0]
    have e : ∑ i, (r • v) i ^ 2 = 1 := by
      rw [← dot_self_eq, dot_smul_left, dot_smul_right, hdot, hrd]
      nth_rw 3 [← mul_self_sqrt h1.le]; field_simp
    have hmax : ∀ i, |(r • v) i| ≤ δ := fun i => by
      rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hr0]
      have : |v i| ≤ δ := by
        refine Fin.cases ?_ (fun i => ?_) i
        · simpa [hv] using h
        · simpa [hv] using d1 i
      calc _ ≤ 1 * |v i| := by gcongr
        _ ≤ _ := by rw [one_mul]; exact this
    have hne : ∀ x, lin (r • v) x ≠ 0 := fun x => by
      rw [lin_smul]
      refine mul_ne_zero hr0.ne' ?_
      have h2 : lin v x = -s * sg (x 0) + lin a (Fin.tail x) := by
        have := lin_cons v (x 0) (Fin.tail x)
        rw [Fin.cons_self_tail] at this
        rw [this]; simp [hv]
      rw [h2]
      cases x 0
      · have := hs (neg (Fin.tail x))
        rw [lin_neg] at this
        simp only [sg]; intro h3; apply this; simp at h3; linarith
      · have := hs (Fin.tail x)
        simp only [sg]; intro h3; apply this; simp at h3; linarith
    have := hreg (n + 1) (r • v) e hmax hne
    have h5 : 0 ≤ c * ∑ i, (r • v) i ^ 4 := by positivity
    linarith
  · refine le_trans ?_ (W_ge_mean v)
    rw [hdot, hv, mean_cons]
    have hm := (abs_le.1 (mean_shift a ha hd (min_le_right _ _) (-s))).1
    have h2 := hQ (-s) (by rwa [abs_neg])
    rw [neg_sq, le_div_iff₀ hr] at h2
    have h3 : 3 * min (min δ (c' / 3)) 1 ≤ c' := by
      have : min (min δ (c' / 3)) 1 ≤ c' / 3 := (min_le_left _ _).trans (min_le_right _ _)
      linarith
    have h4 : 1 ≤ √(1 + s ^ 2) := one_le_sqrt.2 (by linarith [sq_nonneg s])
    have h5 : k0 * √(1 + s ^ 2) ≤ Ex fun x => |lin a x + -s| := by nlinarith
    have h6 := pow_le_pow_left₀ (mul_nonneg k0_pos.le hr.le) h5 2
    rw [mul_pow, sq_sqrt h1.le, k0_sq] at h6
    rw [le_div_iff₀ h1]; exact h6

theorem regular_halfspaces_threshold : ∃ δ > 0, ∀ (n : ℕ) (a : Fin n → ℝ) (s b : ℝ), b = 1 ∨ b = -1 →
    ∑ i, a i ^ 2 = 1 → (∀ i, |a i| ≤ δ) →
    let f : Cube n → ℝ := fun x => if lin a x = s then b else Real.sign (lin a x - s)
    2 / π ≤ (Ex f) ^ 2 + ∑ i, (Ex fun x => f x * sg (x i)) ^ 2 := by
  obtain ⟨δ, hδ, h⟩ := threshold_no_ties
  refine ⟨δ, hδ, fun n a s b hb ha hd => ?_⟩
  -- a shift of `s` smaller than all distances
  obtain ⟨τ, hτ, hτ'⟩ : ∃ τ > 0, ∀ x : Cube n, lin a x ≠ s → τ < |lin a x - s| := by
    have : ∀ᶠ τ in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ x : Cube n, lin a x ≠ s → τ < |lin a x - s| := by
      rw [eventually_all]
      intro x
      by_cases hx : lin a x = s
      · exact Eventually.of_forall fun τ h => absurd hx h
      · filter_upwards [Ioo_mem_nhdsGT (abs_pos.2 (sub_ne_zero.2 hx))] with τ hτ _ using hτ.2
    obtain ⟨τ, h1, h2⟩ := (this.and self_mem_nhdsWithin).exists
    exact ⟨τ, h2, h1⟩
  have hf : ∀ x, (if lin a x = s then b else Real.sign (lin a x - s)) = Real.sign (lin a x - (s - b * τ)) := fun x => by
    have e : lin a x - (s - b * τ) = (lin a x - s) + b * τ := by ring
    rw [e]
    split_ifs with hx
    · rw [hx, sub_self, zero_add]
      rcases hb with rfl | rfl
      · rw [Real.sign_of_pos (by linarith)]
      · rw [Real.sign_of_neg (by linarith)]
    · have h1 := hτ' x hx
      rcases lt_or_gt_of_ne (sub_ne_zero.2 hx) with h2 | h2
      · rw [abs_of_neg h2] at h1
        rw [Real.sign_of_neg h2, Real.sign_of_neg (by rcases hb with rfl | rfl <;> linarith)]
      · rw [abs_of_pos h2] at h1
        rw [Real.sign_of_pos h2, Real.sign_of_pos (by rcases hb with rfl | rfl <;> linarith)]
  have hne : ∀ x, lin a x ≠ s - b * τ := fun x hx => by
    by_cases h0 : lin a x = s
    · rw [h0] at hx
      have : b * τ = 0 := by linarith
      rcases mul_eq_zero.1 this with h1 | h1
      · rcases hb with h2 | h2 <;> rw [h2] at h1 <;> norm_num at h1
      · linarith
    · have h1 := hτ' x h0
      rw [hx, show s - b * τ - s = -(b * τ) by ring, abs_neg, abs_mul, abs_of_pos hτ] at h1
      rcases hb with h2 | h2 <;> rw [h2] at h1 <;> norm_num at h1
  intro f
  have hf' : f = fun x => Real.sign (lin a x - (s - b * τ)) := funext hf
  rw [hf']
  exact h n a (s - b * τ) ha hd hne

end Halfspace
