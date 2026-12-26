import Half.XbPair
import Half.CaseII
import Half.Dist

/-! # Quantitative rounding away from the short even case -/

namespace Halfspace.X
open Real Finset
noncomputable section
variable {n : ℕ} {w : Fin n → ℝ}

lemma halves_error (h : ∀ i, |w i| ≤ 1/2) :
    dot (w - halves w) (w - halves w) ≤ halfDist w / 7 := by
  rw [dot_self_eq, halfDist, sum_div]
  refine sum_le_sum fun i _ => ?_
  rw [Pi.sub_apply]
  by_cases hi : i ∈ bigs w
  · rw [min_big hi, cos_near (w i)]
    have h1 : |(1 / 2 - |w i|)| ≤ 1 / 2 := abs_le.2 ⟨by linarith [h i], by linarith [abs_nonneg (w i)]⟩
    have h2 := seven_sq_le (small_of_sin h1 (by
      rw [← cos_near]
      linarith [sin_sq_add_cos_sq (π*w i), mem_bigs.mp hi]))
    have h3 : (w i - halves w i) ^ 2 = (1 / 2 - |w i|) ^ 2 := by
      simp only [halves, hi, ite_true]
      split_ifs with h4
      · rw [abs_of_nonneg h4]; ring
      · rw [abs_of_neg (not_le.1 h4)]; ring
    rw [h3]; linarith
  · rw [min_small hi]
    have := seven_sq_le (small_of_sin (h i) (le_of_not_gt (mt mem_bigs.mpr hi)))
    simp only [halves, hi, ite_false, sub_zero]; linarith

lemma c2_le (w : Fin n → ℝ) : ∏ i, cos (2 * π * w i) ≤ 1 := by
  by_contra! h
  nlinarith [c2_mul_le w, halfDist_nonneg w, sq_nonneg (halfDist w)]

lemma even_lower (w : Fin n → ℝ) :
    (1 - ∏ i, cos (2 * π * w i)) / 14 - (∏ i, cos (π * w i)) / 2 ≤ Delta 0 w := by
  refine (even_all w).trans ?_
  simp only [Delta, ite_true]
  exact le_add_of_nonneg_right (div_nonneg (sq_nonneg _) (dot_self_nonneg _))

lemma delta_nn (p : Fin 2) (hw : ∀ i, |w i| ≤ 1/2) (hne : p = 0 → dot w w ≠ 0) : 0 ≤ Delta p w := by
  fin_cases p
  · have hn := hne rfl
    change 0 ≤ Delta 0 w
    rcases le_total (dot w w) (1/2) with h | h
    · refine le_trans ?_ (even_small w hn h)
      have h' := pow_le_pow_left₀ (by positivity) (szarek w) 2
      rw [div_pow, sq_sqrt (dot_self_nonneg _), sq_sqrt (by norm_num)] at h'
      rw [sub_nonneg, le_div_iff₀ ((dot_self_nonneg w).lt_of_ne hn.symm)]
      linarith
    · exact (le_min (by norm_num) (mul_nonneg (by norm_num) (halfDist_nonneg w))).trans
        ((even_large w hw h).trans (even_lower w))
  · change 0 ≤ Delta 1 w
    simp only [Delta, one_ne_zero, ite_false, add_zero]
    exact le_trans (by linarith [c1_nonneg hw, c2_le w]) (odd_all w)

lemma long_round {p : Fin 2} (hw : ∀ i, |w i| ≤ 1/2) (hσ : p = 0 → 1/2 ≤ dot w w)
    (hd : Delta p w < 0.00037) :
    halfDist w ≤ 0.037 ∧ Even (bigs w).card ∧ 2 ≤ (bigs w).card := by
  have x0 := halfDist_nonneg w
  have fin : halfDist w ≤ 0.037 → 0 < ∏ i, cos (2 * π * w i) → bigs w ≠ ∅ →
      halfDist w ≤ 0.037 ∧ Even (bigs w).card ∧ 2 ≤ (bigs w).card := by
    intro ht hc hb
    have he := even_bigs hc
    refine ⟨ht, he, ?_⟩
    have h := card_pos.mpr (ne_empty_iff_nonempty.mp hb)
    obtain ⟨r, hr⟩ := he; omega
  fin_cases p
  · change Delta 0 w < 0.00037 at hd
    have hS := hσ rfl
    have h4 := (even_lower w).trans_lt hd
    have h5 := (even_large w hw hS).trans_lt h4
    have hx : halfDist w ≤ 0.037 := by rcases min_lt_iff.mp h5 with h | h <;> linarith
    refine fin hx (by linarith [c1_le hw hS]) ?_
    intro he
    have h : halves w = 0 := by funext i; exact (isHalf_halves w).2 i (by simp [he])
    have hn := halves_error hw
    rw [h, sub_zero] at hn
    linarith
  · change Delta 1 w < 0.00037 at hd
    have h4 := (odd_all w).trans_lt (by simpa [Delta] using hd : 1 / 2 - Ex (fun x => sd 1 (lin w x) ^ 2) < 0.00037)
    have c1n := c1_nonneg hw
    have hm := c2_mul_le w
    have h5 : 0.994 < ∏ i, cos (2 * π * w i) := by linarith
    have h6 : ∏ i, cos (π * w i) < 0.001 := by linarith [c2_le w]
    have hx : halfDist w ≤ 0.037 := by nlinarith [sq_nonneg (halfDist w)]
    refine fin hx (by linarith) ?_
    intro h8
    have h9 : (∏ i, cos (π * w i)) ^ 2 = ∏ i, (1 - sin (π * w i) ^ 2) := by
      rw [← prod_pow]; exact prod_congr rfl fun i _ => cos_sq' _
    have h10 := one_sub_sum_le (f := fun i => sin (π * w i) ^ 2) (fun i => sq_nonneg _) (fun i => sin_sq_le_one _) univ
    have h11 : ∑ i, sin (π * w i) ^ 2 = halfDist w := sum_congr rfl fun i _ => (min_small (by rw [h8]; simp)).symm
    rw [← h9, h11] at h10
    nlinarith

theorem near_cases {p : Fin 2} (hw : ∀ i, |w i| ≤ 1/2) (hne : p = 0 → dot w w ≠ 0)
    (hs : √(dot w w) ≤ 3.2) (hd : Delta p w < 0.00037) :
    (p = 0 ∧ ∃ u t, IsPair u ∧ 0 < t ∧ t ≤ (1/2 : ℝ) ∧ dot (w - t • u) (w - t • u) ≤ (0.015*t)^2) ∨
    ∃ A U, IsHalf A U ∧ Even A.card ∧ 2 ≤ A.card ∧ A.card ≤ 44 ∧ dot (w-U) (w-U) ≤ 0.074^2 := by
  by_cases ht : p = 0 → 1/2 ≤ dot w w
  · obtain ⟨hx,he,hb⟩ := long_round hw ht hd
    have hr : dot (w - halves w) (w - halves w) ≤ 0.074^2 := (halves_error hw).trans (by linarith)
    refine Or.inr ⟨bigs w, halves w, isHalf_halves w, he, hb, ?_, hr⟩
    have h := sqrt_dot_add_le w (halves w - w)
    rw [add_sub_cancel, dot_sub_self, dot_comm (halves w) w, half_dot (isHalf_halves w)] at h
    rw [dot_sub_self, half_dot (isHalf_halves w)] at hr
    have h' : √((bigs w).card / 4 : ℝ) ≤ 3.274 := h.trans
      (by linarith [sqrt_le_iff.mpr ⟨show (0:ℝ) ≤ 0.074 by norm_num,
        show ((bigs w).card : ℝ) / 4 - 2*dot w (halves w) + dot w w ≤ 0.074^2 by linarith⟩])
    have e : ((bigs w).card : ℝ) ≤ 44 := by linarith [(sqrt_le_iff.mp h').2]
    exact_mod_cast e
  · push Not at ht
    obtain ⟨rfl,hσ⟩ := ht
    exact Or.inl ⟨rfl, short_even (hne rfl) hσ.le hd⟩

end
end Halfspace.X
