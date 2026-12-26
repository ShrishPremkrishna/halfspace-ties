import Half.ZInterface

/-! # Thresholds at the cutoff 1/3000 -/

namespace Halfspace.Z
open Real Finset Filter X

lemma Q_gain (s : ℝ) (hs : 0.074 ≤ |s|) :
    k0 + 8 * (1 / 3000) ^ 2 ≤ Q s / √(1 + s ^ 2) := by
  refine le_trans ?_ (Q_mono (by norm_num) hs)
  rw [le_div_iff₀ (by positivity)]
  refine le_trans ?_ (Q_lower (by norm_num))
  have hu : √(1 + (0.074 : ℝ) ^ 2) ≤ 1.0027343 := by
    rw [sqrt_le_left (by norm_num)]; norm_num
  have hk := k0_pos
  refine (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ k0 + 8 * (1 / 3000) ^ 2)).trans ?_
  linarith [k0_lower]

lemma threshold_free (reg : Goal) (m : ℕ) (a : Fin m → ℝ) (s : ℝ)
    (ha : ∑ i, a i ^ 2 = 1) (hd : ∀ i, |a i| ≤ 1 / 3000) (hs : ∀ x, lin a x ≠ s) :
    2 / π ≤ (Ex fun x => Real.sign (lin a x - s)) ^ 2 +
      ∑ i, (Ex fun x => Real.sign (lin a x - s) * sg (x i)) ^ 2 := by
  have h4 := fourth_le a ha hd
  rw [← W_cons]
  set v : Fin (m + 1) → ℝ := Fin.cons (-s) a with hv
  have hdot : dot v v = 1 + s ^ 2 := by rw [hv, dot_cons, dot_self_eq, ha]; ring
  have h1 : 0 < 1 + s ^ 2 := by positivity
  have hr := sqrt_pos.2 h1
  rcases le_total |s| (0.074) with h | h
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
    have hmax : ∀ i, |(r • v) i| ≤ 0.074 := fun i => by
      refine (hle i).trans (Fin.cases ?_ (fun j => ?_) i)
      · simpa [hv] using h
      · simpa [hv] using ((hd j).trans (show (1 : ℝ) / 3000 ≤ 0.074 by norm_num))
    have hord : ∀ i, i ≠ 0 → |(r • v) i| ≤ 1 / 3000 := by
      intro i
      refine Fin.cases (by simp) (fun j _ => ?_) i
      exact (hle _).trans (by simpa [hv] using hd j)
    have hsum : ∑ i, (r • v) i ^ 4 ≤ 0.000031 := by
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

theorem threshold (reg : Goal) (n : ℕ) (a : Fin n → ℝ) (s b : ℝ)
    (hb : b = 1 ∨ b = -1) (ha : ∑ i, a i ^ 2 = 1) (hd : ∀ i, |a i| ≤ 1 / 3000) :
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


theorem homogeneous_small (reg : Goal) (n : ℕ) (a : Fin n → ℝ) (ha : ∑ i, a i ^ 2 = 1)
    (hd : ∀ i, |a i| ≤ 1 / 3000) (ht : ∀ x, lin a x ≠ 0) :
    2 / π + 1 / 10 ^ 7 * ∑ i, a i ^ 4 ≤ W a := by
  obtain ⟨_, _, _, ⟨j, _⟩, _⟩ := exists_max a ha
  exact reg n a ha (fun i => by linarith [hd i]) (by linarith [fourth_le a ha hd])
    ⟨j, fun i _ => hd i⟩ ht

end Halfspace.Z
