import Half.XInterface
import Half.XaTail

/-! # The two projections at a resonance -/

namespace Halfspace.X
open Real Finset

variable {n : ℕ} {k : Fin n → ℤ} {p : Fin 2} {d : ℝ} {w : Fin n → ℝ}

lemma profile_P (h : Profile k p d) : 0 < P k := by
  have := h.pos
  have := k0_pos
  unfold P z
  positivity

lemma profile_d (h : Profile k p d) : 0 ≤ d := by
  have hex : (univ : Finset (Fin n)).Nonempty := by
    by_contra! h0
    have hN := h.pos
    simp [N, h0] at hN
  obtain ⟨i, -⟩ := hex
  have hi := h.nn i
  refine le_trans ?_ (h.bound i)
  unfold z kr
  positivity

lemma corr_scaled (hc : Estimates k p d)
    (ho : dot (kr k) w = -dot w w) (hs : √(dot w w) ≤ 4) :
    -dot w w - √(dot w w) * (2 * d * √(theta k) + 1 / 10 ^ 7) ≤
      Ex (fun x => Real.sign (lin (kr k) x) * lin w x) / P k := by
  by_cases hw : w = 0
  · simp [hw, dot]
  have hpos := hat_pos hw
  have hsq := sq_sqrt (dot_self_nonneg w)
  have he : dot (kr k) (hat w) = -√(dot w w) := by
    rw [hat, dot_smul_right, ho]
    field_simp
    nlinarith
  have h1 := hc.corr (hat w) (hat_self hw)
  rw [he, ite_eq_left (by rwa [abs_neg, abs_of_pos hpos]), add_zero] at h1
  have h2 := mul_le_mul_of_nonneg_left (abs_le.mp h1).1 hpos.le
  have hl : ∀ x, Real.sign (lin (kr k) x) * lin w x =
      √(dot w w) * (Real.sign (lin (kr k) x) * lin (hat w) x) := fun x => by
    rw [lin_hat w x]; ring
  rw [Ex_congr hl, Ex_mul_left, mul_div_assoc]
  linarith

lemma scaled_W (h : Profile k p d) (a : Fin n → ℝ) :
    W a / P k ^ 2 = N k * (W a / k0 ^ 2) := by
  have hp := h.pos
  have hk := k0_pos
  rw [P, z, mul_pow, div_pow, sq_sqrt hp.le]
  field_simp

/-- Supply a lower bound for the difference of the two absolute moments, divided by P.
It also bounds the orthogonal correlation from below. -/
lemma project (h : Profile k p d) (hc : Estimates k p d)
    (ho : dot (kr k) w = -dot w w) (hf : ∀ x, lin (kr k + w) x ≠ 0)
    {t : ℝ} (ht : t ≤ Ex (fun x => |lin (kr k + w) x|) / P k - Ex (fun x => |lin (kr k) x|) / P k) :
    theta k / 6 - 2 * ep p - 2 / 10 ^ 7 + dot w w + 2 * t + (max t 0) ^ 2 / dot w w ≤
      N k * (W (kr k + w) / k0 ^ 2 - 1) := by
  have hp := profile_P h
  set a := kr k + w with ha
  have ha0 : 0 < dot a a := by
    refine lt_of_le_of_ne (dot_self_nonneg a) fun he => ?_
    have e := hf (fun _ => true)
    rw [(dot_self_eq_zero a).mp he.symm, lin_zero] at e
    exact e rfl
  have haa : dot a a = N k - dot w w := by
    rw [ha, dot_add_self, ho, dot_self_eq (kr k)]
    unfold N; ring
  have haw : dot a w = 0 := by rw [ha, dot_add_left, ho, neg_add_cancel]
  have hb := W_ge2 a a w haw
  simp only [sign_mul_abs'] at hb
  have hb' := div_le_div_of_nonneg_right hb (sq_nonneg (P k))
  rw [add_div, div_right_comm _ (dot a a), div_right_comm _ (dot w w),
    ← div_pow, ← div_pow, scaled_W h] at hb'
  set m := Ex (fun x => |lin a x|) / P k
  set r := Ex (fun x => Real.sign (lin a x) * lin w x) / P k
  have hr : t ≤ r := by
    rw [← sub_div] at ht
    refine ht.trans (div_le_div_of_nonneg_right ?_ hp.le)
    rw [← Ex_sub]
    refine Ex_mono fun x => ?_
    have h1 : Real.sign (lin a x) * lin (kr k) x ≤ |lin (kr k) x| :=
      (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (abs_sign_le _))
    have h2 : Real.sign (lin a x) * (lin (kr k) x + lin w x) = |lin a x| := by
      rw [← lin_add, ← ha, sign_mul_abs']
    linarith
  have hsq : max t 0 ^ 2 / dot w w ≤ r ^ 2 / dot w w := by
    refine div_le_div_of_nonneg_right ?_ (dot_self_nonneg w)
    rw [← sq_abs r]
    exact pow_le_pow_left₀ (le_max_right _ _) (max_le (hr.trans (le_abs_self _)) (abs_nonneg _)) 2
  have hm : 2 * m - dot a a ≤ m ^ 2 / dot a a := by
    rw [le_div_iff₀ ha0]
    nlinarith [sq_nonneg (m - dot a a)]
  linarith only [hb', hsq, hm, haa, ht, hc.first]

lemma square_loss {s t e : ℝ} (hs : 0 ≤ s) (ht : t ≤ s) (he : 0 ≤ e) :
    max t 0 ^ 2 / s ^ 2 - 2 * e ≤ max (t - s * e) 0 ^ 2 / s ^ 2 := by
  rcases hs.eq_or_lt with h | h
  · simp [← h, he]
  rw [sub_le_iff_le_add, div_le_iff₀ (by positivity), add_mul, div_mul_cancel₀ _ (by positivity)]
  have ht' : max t 0 ≤ s := max_le ht hs
  have h1 : max t 0 - s * e ≤ max (t - s * e) 0 := by
    rw [sub_le_iff_le_add]
    exact max_le (by linarith [le_max_left (t - s * e) 0])
      (add_nonneg (le_max_right _ _) (mul_nonneg hs he))
  have h2 := mul_le_mul_of_nonneg_left h1 (le_max_right t 0)
  have h3 := mul_le_mul_of_nonneg_right ht' (mul_nonneg hs he)
  nlinarith [sq_nonneg (max t 0 - max (t - s * e) 0)]

theorem early_excess (h : Early k p d w) (hc : Estimates k p d) (hh : Hinge k p d w) :
    Excess k p d w := by
  set s := √(dot w w)
  have hs : 0 ≤ s := sqrt_nonneg _
  have hs2 : s ^ 2 = dot w w := sq_sqrt (dot_self_nonneg w)
  set e := 1.26 * d + eps k + 2 * d * √(theta k) + 1 / 10 ^ 7
  have he : 0 ≤ e := by
    have := profile_d h.toProfile
    have : 0 ≤ eps k := by unfold eps; split <;> norm_num
    positivity
  set u := Ex fun x => H p (lin w x)
  have hcorr := corr_scaled hc h.orth (by linarith [h.size])
  unfold Hinge at hh
  rw [Ex_sub, Ex_sub, sub_div, sub_div] at hh
  have ht : u - dot w w - s * e ≤
      Ex (fun x => |lin (kr k + w) x|) / P k - Ex (fun x => |lin (kr k) x|) / P k := by
    unfold e u
    linarith
  have hproj := project h.toProfile hc h.orth h.free ht
  have hu : 2 * u = dot w w + (if p = 0 then 1 else 0) - Ex (fun x => sd p (lin w x) ^ 2) := by
    unfold u
    rw [← Ex_mul_left, Ex_congr (fun x => sd_sq_H p (lin w x)), Ex_sub, Ex_add, Ex_sq, Ex_const]
  unfold Excess Delta
  by_cases hp : p = 0
  · subst p
    simp only [ep, ite_true] at hu hproj ⊢
    have ht' : u - dot w w ≤ s := by
      have hH := Ex_mono (fun x => H_le (lin w x))
      rw [Ex_add, Ex_sq] at hH
      exact sub_le_iff_le_add.mpr (hH.trans (add_le_add_left (Ex_abs_le w) _))
    have hq := square_loss hs ht' he
    rw [hs2] at hq
    unfold e u s at hq hproj
    unfold e at he
    linarith
  · simp only [ite_eq_right hp] at hu ⊢
    have hq : 0 ≤ max (u - dot w w - s * e) 0 ^ 2 / dot w w :=
      div_nonneg (sq_nonneg _) (dot_self_nonneg w)
    unfold ep at hproj
    rw [ite_eq_right hp] at hproj
    unfold e u s at hq hproj
    unfold e at he
    linarith

/-- C3 is needed only at even parity. -/
structure Central (k : Fin n → ℤ) : Prop where
  mass : 0.999 ≤ Ex (fun x => if lin (kr k) x = 0 then (1 : ℝ) else 0) / P k
  moment : ∀ v : Fin n → ℝ, dot v v = 1 → |dot (kr k) v| ≤ 4 →
    0.39 ≤ Ex (fun x => |lin v x| * (if lin (kr k) x = 0 then 1 else 0)) / P k

lemma central_nonzero (hc : Central k) (hf : ∀ x, lin (kr k + w) x ≠ 0) :
    dot w w ≠ 0 := by
  intro h
  rw [(dot_self_eq_zero w).mp h, add_zero] at hf
  have := hc.mass
  simp [hf] at this
  norm_num at this

lemma late_moment (h : Profile k p d) (hc : Estimates k p d) (hz : p = 0 → Central k)
    (ho : dot (kr k) w = -dot w w) (hf : ∀ x, lin (kr k + w) x ≠ 0)
    (hs : √(dot w w) ≤ 0.32) :
    -dot w w + √(dot w w) * (if p = 0 then 0.389 else -0.001) ≤
      Ex (fun x => |lin (kr k + w) x|) / P k - Ex (fun x => |lin (kr k) x|) / P k := by
  have hp := profile_P h
  have h1 := Ex_mono (fun x => abs_add_ge ∅ (by simp) (lin (kr k) x) (lin w x))
  simp only [rest, sum_empty, add_zero, ← lin_add, Ex_add] at h1
  have h2 := div_le_div_of_nonneg_right h1 hp.le
  rw [add_div, add_div] at h2
  have ht := corr_scaled hc ho (by linarith)
  have h3 : 2 * d * √(theta k) + 1 / 10 ^ 7 ≤ 0.001 := by
    have hd := profile_d h
    have ht' : √(theta k) ≤ 3.2 := by rw [sqrt_le_left (by norm_num)]; linarith [h.fourth]
    have h4 : 2 * d * √(theta k) ≤ 2 * 0.00014 * 3.2 := by gcongr; exact h.d_le
    linarith
  have h4 := mul_le_mul_of_nonneg_left h3 (sqrt_nonneg (dot w w))
  split_ifs with h0
  · have hw : w ≠ 0 := mt (dot_self_eq_zero w).mpr (central_nonzero (hz h0) hf)
    have hpos := hat_pos hw
    have he : dot (kr k) (hat w) = -√(dot w w) := by
      rw [hat, dot_smul_right, ho]
      field_simp
      nlinarith [sq_sqrt (dot_self_nonneg w)]
    have hm := (hz h0).moment (hat w) (hat_self hw) (by
      rw [he, abs_neg, abs_of_pos hpos]; linarith)
    have heq : ∀ x, |lin w x| * (if lin (kr k) x = 0 then 1 else 0) =
        √(dot w w) * (|lin (hat w) x| * (if lin (kr k) x = 0 then 1 else 0)) := by
      intro x
      rw [lin_hat w x, abs_mul, abs_of_pos hpos, mul_assoc]
    rw [Ex_congr heq, Ex_mul_left, mul_div_assoc] at h2
    linarith [mul_le_mul_of_nonneg_left hm hpos.le]
  · have hn : 0 ≤ Ex (fun x => |lin w x| * (if lin (kr k) x = 0 then 1 else 0)) / P k :=
      div_nonneg (Ex_nonneg (fun x => by split <;> simp)) hp.le
    linarith

theorem late_gain (h : Profile k p d) (hc : Estimates k p d) (hz : p = 0 → Central k)
    (ho : dot (kr k) w = -dot w w) (hf : ∀ x, lin (kr k + w) x ≠ 0)
    (hs : √(dot w w) ≤ 0.32) (ht : 3.36 ≤ theta k) :
    0.03 ≤ N k * (W (kr k + w) / k0 ^ 2 - 1) := by
  refine le_trans ?_ (project h hc ho hf (late_moment h hc hz ho hf hs))
  set s := √(dot w w)
  have hsq : s ^ 2 = dot w w := sq_sqrt (dot_self_nonneg w)
  have hs0 : 0 ≤ s := sqrt_nonneg _
  unfold ep
  split_ifs with hp
  · have hw := central_nonzero (hz hp) hf
    have hpos := lt_of_le_of_ne (dot_self_nonneg w) hw.symm
    have hnn : 0 ≤ -dot w w + s * 0.389 := by nlinarith
    rw [max_eq_left hnn, ← hsq, show -s ^ 2 + s * 0.389 = (0.389 - s) * s by ring,
      mul_pow, mul_div_cancel_right₀ _ (by rwa [hsq])]
    linarith
  · have hn : 0 ≤ max (-dot w w + s * -0.001) 0 ^ 2 / dot w w :=
      div_nonneg (sq_nonneg _) (dot_self_nonneg w)
    nlinarith

end Halfspace.X
