import Half.XaTail
import Half.HeadTail

/-! # Explicit reduction from arbitrary thresholds to a single exceptional coefficient -/

namespace Halfspace.X

open Finset Real Filter MeasureTheory

variable {n : ℕ}

lemma fourth_le (a : Fin n → ℝ) (ha : ∑ i, a i ^ 2 = 1) {δ : ℝ} (hd : ∀ i, |a i| ≤ δ) :
    ∑ i, a i ^ 4 ≤ δ ^ 2 := by
  obtain ⟨A, -, -, ⟨i, hi⟩, -, h⟩ := exists_max a ha
  rw [← hi] at h
  exact h.trans (pow_le_pow_left₀ (abs_nonneg _) (hd i) 2)

/-- A uniform estimate for the shifted moment. -/
lemma mean_error (a : Fin n → ℝ) (ha : ∑ i, a i ^ 2 = 1) (s : ℝ) :
    |Ex (fun x => |lin a x + s|) - Q s| ≤ 8 * ∑ i, a i ^ 4 := by
  have i1 := moment_integrable a s
  have i2 := Q_integrable s
  obtain ⟨i3, h⟩ := tail_transfer a ha
  rw [moment_eq, Q, ← mul_sub, ← integral_sub i1 i2, abs_mul, abs_of_pos (by positivity : 0 < 2 / π)]
  have hpt : ∀ t ∈ Set.Ioi (0 : ℝ), |(1 - cos (t * s) * ∏ i, cos (t * a i)) / t ^ 2 -
      (1 - cos (t * s) * exp (-t ^ 2 / 2)) / t ^ 2| ≤
      |exp (-t ^ 2 / 2) - ∏ i, cos (t * a i)| / t ^ 2 := by
    intro t ht
    rw [← sub_div, show ∀ u v c : ℝ, 1 - c * u - (1 - c * v) = c * (v - u) from
      fun u v c => by ring, abs_div, abs_mul, abs_of_nonneg (sq_nonneg t)]
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _)) (sq_nonneg _)
  have hπ : 2 / π ≤ 2 / 3 := by gcongr; exact pi_gt_three.le
  have hh := (setIntegral_mono_on (i1.sub i2).abs i3 measurableSet_Ioi hpt).trans h
  refine (mul_le_mul hπ (abs_integral_le_integral_abs.trans hh) (abs_nonneg _) (by norm_num)).trans ?_
  linarith

/-- Integrating the tangent bound for the exponential twice. -/
lemma Q_lower {s : ℝ} (hs : 0 ≤ s) :
    k0 * (1 + s ^ 2 / 2 - s ^ 4 / 24) ≤ Q s := by
  have h1 := le_of_deriv_nonneg (f := fun y => Q1 y - k0 * (y - y ^ 3 / 6))
    (f' := fun y => k0 * (exp (-y ^ 2 / 2) - (1 - y ^ 2 / 2))) (b := s)
    (fun y => by
      refine ((Q1_deriv y).sub (((hasDerivAt_id y).sub ((hasDerivAt_pow 3 y).div_const 6)).const_mul k0)).congr_deriv ?_
      simp; ring) (by simp [Q1_zero]) (fun y _ _ => by
      exact mul_nonneg k0_pos.le (by linarith [add_one_le_exp (-y ^ 2 / 2)]))
  have h2 := le_of_deriv_nonneg (f := fun y => Q y - k0 * (1 + y ^ 2 / 2 - y ^ 4 / 24))
    (f' := fun y => Q1 y - k0 * (y - y ^ 3 / 6)) (b := s)
    (fun y => by
      refine ((Q_deriv y).sub (((((hasDerivAt_pow 2 y).div_const 2).const_add 1).sub
        ((hasDerivAt_pow 4 y).div_const 24)).const_mul k0)).congr_deriv ?_
      norm_num only [Nat.cast_ofNat, pow_one]; ring) (by simp [Q_zero]) h1
  exact sub_nonneg.mp (h2 s hs le_rfl)

/-- Monotonicity of the normalized shifted mean. -/
lemma Q_mono {t s : ℝ} (ht : 0 < t) (hs : t ≤ |s|) :
    Q t / √(1 + t ^ 2) ≤ Q s / √(1 + s ^ 2) := by
  have hd : ∀ s, HasDerivAt (fun s => Q s ^ 2 / (1 + s ^ 2)) (2 * Q s * (Q1 s - s * (k0 * exp (-s ^ 2 / 2))) / (1 + s ^ 2) ^ 2) s := fun s => by
    have h1 : (1 + s ^ 2) ≠ 0 := by positivity
    refine (((Q_deriv s).pow 2).div ((hasDerivAt_pow 2 s).const_add 1) h1).congr_deriv ?_
    congr 1
    have := Q_split s
    push_cast
    simp only [Pi.pow_apply, pow_one]
    linear_combination (2 * Q s * s) * (-this)
  have hm : StrictMonoOn (fun s => Q s ^ 2 / (1 + s ^ 2)) (Set.Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) (fun s _ => (hd s).continuousAt.continuousWithinAt) fun s hs => ?_
    rw [interior_Ici] at hs
    rw [(hd s).deriv]
    have h1 := num_pos hs
    have h2 := Q_pos (le_of_lt hs)
    positivity
  have e : ∀ s, Q s / √(1 + s ^ 2) = √(Q |s| ^ 2 / (1 + |s| ^ 2)) := fun s => by
    have h1 : Q |s| = Q s := by rcases abs_choice s with h | h <;> rw [h]; exact Q_neg s
    have h2 : 0 ≤ Q s := by rw [← h1]; exact (Q_pos (abs_nonneg s)).le
    rw [h1, sq_abs, sqrt_div (sq_nonneg _), sqrt_sq h2]
  rw [e t, e s, abs_of_pos ht]
  exact sqrt_le_sqrt (hm.monotoneOn ht.le (abs_nonneg s) hs)

lemma Q_gain (s : ℝ) (hs : 1 / 8000 ≤ |s|) :
    k0 + 8 * (1 / 10 ^ 9) ^ 2 ≤ Q s / √(1 + s ^ 2) := by
  refine le_trans ?_ (Q_mono (by norm_num) hs)
  rw [le_div_iff₀ (by positivity)]
  refine le_trans ?_ (Q_lower (by norm_num))
  have hu : √(1 + ((1 : ℝ) / 8000) ^ 2) ≤ 1.00000000781249997 := by
    rw [sqrt_le_left (by norm_num)]; norm_num
  have hk := k0_pos
  refine (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ k0 + 8 * (1 / 10 ^ 9) ^ 2)).trans ?_
  linarith [k0_lower]

/-- The homogeneous statement with a single exceptional coordinate. -/
def Homogeneous : Prop :=
  ∀ (m : ℕ) (a : Fin m → ℝ), ∑ i, a i ^ 2 = 1 →
    (∀ i, |a i| ≤ 0.00013) → (∑ i, a i ^ 4 ≤ 257 * (1 / 10 ^ 9) ^ 2) →
    (∃ j, ∀ i, i ≠ j → |a i| ≤ 1 / 10 ^ 9) → (∀ x, lin a x ≠ 0) →
    2 / π + 1 / 10 ^ 7 * ∑ i, a i ^ 4 ≤ W a

lemma threshold_free (reg : Homogeneous) (m : ℕ) (a : Fin m → ℝ) (s : ℝ)
    (ha : ∑ i, a i ^ 2 = 1) (hd : ∀ i, |a i| ≤ 1 / 10 ^ 9) (hs : ∀ x, lin a x ≠ s) :
    2 / π ≤ (Ex fun x => Real.sign (lin a x - s)) ^ 2 +
      ∑ i, (Ex fun x => Real.sign (lin a x - s) * sg (x i)) ^ 2 := by
  have h4 := fourth_le a ha hd
  rw [← W_cons]
  set v : Fin (m + 1) → ℝ := Fin.cons (-s) a with hv
  have hdot : dot v v = 1 + s ^ 2 := by rw [hv, dot_cons, dot_self_eq, ha]; ring
  have h1 : 0 < 1 + s ^ 2 := by positivity
  have hr := sqrt_pos.2 h1
  rcases le_total |s| (1 / 8000) with h | h
  · set r := (√(1 + s ^ 2))⁻¹ with hrd
    have hr0 : 0 < r := by positivity
    have hr1 : r ≤ 1 := inv_le_one_of_one_le₀ (one_le_sqrt.2 (by linarith [sq_nonneg s]))
    rw [← W_smul v hr0]
    have e : ∑ i, (r • v) i ^ 2 = 1 := by
      rw [← dot_self_eq, dot_smul_left, dot_smul_right, hdot, hrd]
      nth_rw 3 [← mul_self_sqrt h1.le]; field_simp
    have hle (i : Fin (m + 1)) : |(r • v) i| ≤ |v i| := by
      rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hr0]
      exact mul_le_of_le_one_left (abs_nonneg _) hr1
    have hmax : ∀ i, |(r • v) i| ≤ 0.00013 := fun i => by
      refine (hle i).trans (Fin.cases ?_ (fun j => ?_) i)
      · simpa [hv] using (h.trans (show (1 : ℝ) / 8000 ≤ 0.00013 by norm_num))
      · simpa [hv] using ((hd j).trans (show (1 : ℝ) / 10 ^ 9 ≤ 0.00013 by norm_num))
    have hord : ∀ i, i ≠ 0 → |(r • v) i| ≤ 1 / 10 ^ 9 := by
      intro i
      refine Fin.cases (by simp) (fun j _ => ?_) i
      exact (hle _).trans (by simpa [hv] using hd j)
    have hsum : ∑ i, (r • v) i ^ 4 ≤ 257 * (1 / 10 ^ 9) ^ 2 := by
      calc _ ≤ ∑ i, v i ^ 4 := sum_le_sum fun i _ => by
              simpa only [← abs_pow, abs_of_nonneg (show 0 ≤ (r • v) i ^ 4 by positivity),
                abs_of_nonneg (show 0 ≤ v i ^ 4 by positivity)] using pow_le_pow_left₀ (abs_nonneg _) (hle i) 4
        _ = s ^ 4 + ∑ i, a i ^ 4 := by rw [Fin.sum_univ_succ]; simp [hv]; ring
        _ ≤ _ := by
          have hsu := pow_le_pow_left₀ (abs_nonneg _) h 4
          rw [← abs_pow, abs_of_nonneg (by positivity : 0 ≤ s ^ 4)] at hsu
          linarith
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
    exact le_trans (le_add_of_nonneg_right (by positivity)) (reg _ _ e hmax hsum ⟨0, hord⟩ hne)
  · refine le_trans ?_ (W_ge_mean v)
    rw [hdot, hv, mean_cons]
    have hm := (abs_le.1 (mean_error a ha (-s))).1
    have h2 := Q_gain (-s) (by rwa [abs_neg])
    rw [neg_sq, le_div_iff₀ hr] at h2
    have hr1 : 1 ≤ √(1 + s ^ 2) := one_le_sqrt.2 (by linarith [sq_nonneg s])
    have h5 : k0 * √(1 + s ^ 2) ≤ Ex fun x => |lin a x + -s| := by linarith
    have h6 := pow_le_pow_left₀ (mul_nonneg k0_pos.le hr.le) h5 2
    rw [mul_pow, sq_sqrt h1.le, k0_sq] at h6
    rw [le_div_iff₀ h1]; exact h6

theorem threshold (reg : Homogeneous) (n : ℕ) (a : Fin n → ℝ) (s b : ℝ)
    (hb : b = 1 ∨ b = -1) (ha : ∑ i, a i ^ 2 = 1) (hd : ∀ i, |a i| ≤ 1 / 10 ^ 9) :
    let f : Cube n → ℝ := fun x => if lin a x = s then b else Real.sign (lin a x - s)
    2 / π ≤ (Ex f) ^ 2 + ∑ i, (Ex fun x => f x * sg (x i)) ^ 2 := by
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
  exact threshold_free reg n a (s - b * τ) ha hd hne

end Halfspace.X
