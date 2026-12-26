import Half.ZaPeak

/-! # Integrated estimates on one window and beyond a given number of windows -/

namespace Halfspace.Z
open Finset Real MeasureTheory Filter X
noncomputable section
variable {n : ℕ} {a : Fin n → ℝ} {e : Fin n} {s r t U L R T q : ℝ}

lemma bell {c w B : ℝ} (hL : 0 < L) (hLR : L ≤ R)
    (hT : 0 < T) (hc : 0 ≤ c) (hw : 0 < w) (hb : 0 ≤ B) (hg : π ≤ B ^ 2 * w)
    (h : ∀ t ∈ Set.Ioc L R, 0 < residual a t →
      T ≤ t ∧ exp (-(D a t) ^ 2 / 2) ≤ c * exp (-w * (t - s) ^ 2)) :
    ∫ t in Set.Ioc L R, residual a t ≤ c * B / T ^ 2 := by
  have hgi := integrable_exp_neg_mul_sq hw
  have hi : ∫ t in Set.Ioc L R, exp (-w * (t - s) ^ 2) ≤ B := by
    rw [← intervalIntegral.integral_of_le hLR, intervalIntegral.integral_comp_sub_right
      (fun t : ℝ => exp (-w * t ^ 2)), intervalIntegral.integral_of_le (by linarith)]
    refine (setIntegral_le_integral hgi (Eventually.of_forall fun t => (exp_pos _).le)).trans ?_
    rwa [integral_gaussian, sqrt_le_left hb, div_le_iff₀ hw]
  have hj := (residual_int a hL).mono_set (show Set.Ioc L R ⊆ Set.Ioi L from Set.Ioc_subset_Ioi_self)
  have hc' : Continuous (fun t => c * exp (-w * (t - s) ^ 2) / T ^ 2) := by fun_prop
  refine (setIntegral_mono_on hj hc'.integrableOn_Ioc measurableSet_Ioc ?_).trans ?_
  case refine_2 => rw [integral_div, integral_const_mul]; gcongr
  intro t ht
  by_cases hd : 0 < residual a t
  · obtain ⟨hlt, hpt⟩ := h t ht hd
    refine (residual_le _ _).trans ?_
    gcongr
  · exact (le_of_not_gt hd).trans (by positivity)

lemma Window.diam (h : Window a e U) (hw : R ≤ L + U)
    (hr : r ∈ Set.Ioc L R) (hp : 0 < residual a r)
    (ht : t ∈ Set.Ioc L R) (htp : 0 < residual a t) : |t - r| ≤ 14 :=
  h.close htp hp (abs_lt.mpr ⟨by linarith [ht.1, hr.2], by linarith [ht.2, hr.1]⟩)

lemma Window.regular (h : Window a e U) (hL : 0 < L) (hLR : L ≤ R) (hw : R ≤ L + U)
    (hT : 0 < T) (hd : ∀ t ∈ Set.Ioc L R, 0 < residual a t → T ≤ t) :
    ∫ t in Set.Ioc L R, residual a t ≤ 2.52 / T ^ 2 := by
  by_cases he : ∃ r ∈ Set.Ioc L R, 0 < residual a r
  · obtain ⟨r, hr, hp⟩ := he
    obtain ⟨s, hs⟩ := h.center hp
    rw [← one_mul (2.52 : ℝ)]
    refine bell (s := s) hL hLR hT (by norm_num) (show 0 < (0.497 : ℝ) by norm_num)
      (by norm_num) (by linarith [pi_lt_d4]) ?_
    intro t ht htp
    refine ⟨hd t ht htp, ?_⟩
    rw [one_mul, exp_le_exp]
    linarith [hs.crude (h.diam hw hr hp ht htp)]
  push Not at he
  exact (setIntegral_nonpos measurableSet_Ioc he).trans (by positivity)

lemma Window.sharp (h : Window a e U) (hL : 0 < L) (hLR : L ≤ R) (hw : R ≤ L + U)
    (hT : 0 < T) (hd : ∀ t ∈ Set.Ioc L R, 0 < residual a t → T ≤ t)
    (hr : r ∈ Set.Ioc L R) (hs : Center a e r s)
    {w B : ℝ} (hw' : 0 < w) (hw1 : w ≤ 1 / 2) (hb : 0 ≤ B) (hg : π ≤ B ^ 2 * w)
    (hc : a e ^ 2 + 0.00001 ≤ (1 - 2 * w) ^ 2) :
    ∫ t in Set.Ioc L R, residual a t ≤ exp (-w * gamma a s ^ 2) * B / T ^ 2 := by
  refine bell (s := s) hL hLR hT (exp_pos _).le hw' hb hg ?_
  intro t ht htp
  refine ⟨hd t ht htp, ?_⟩
  rw [← exp_add, exp_le_exp]
  linarith [hs.sharp (h.diam hw hr hs.peak ht htp) htp (by linarith) (by linarith) hc]

lemma telescope (hu : 0 < U) (hq : 1 / 2 < q) :
    2.52 / (q * U) ^ 2 ≤
      2.52 / U ^ 2 * (1 / (q - 0.5) - 1 / (q + 1 - 0.5)) := by
  have h1 : 0 < q - 0.5 := by linarith
  have h2 : 0 < q + 1 - 0.5 := by linarith
  have h3 : 0 < q := by linarith
  field_simp
  linarith

lemma Window.rest (h : Window a e U) (hq : 1 / 2 < q) :
    ∫ t in Set.Ioi (q * U), residual a t ≤ 2.52 / U ^ 2 * (1 / (q - 0.5)) := by
  have hu := h.pos
  have hq0 : 0 < q := by linarith
  have hi := residual_int a (show 0 < q * U by positivity)
  have step (m : ℕ) : ∫ t in Set.Ioc (q * U) (((m : ℝ) + q) * U), residual a t ≤
      2.52 / U ^ 2 * (1 / (q - 0.5) - 1 / ((m : ℝ) + q - 0.5)) := by
    induction m with
    | zero => simp
    | succ m ih =>
      set L := ((m : ℝ) + q) * U
      have hl : q * U ≤ L := by unfold L; nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) hu.le]
      have hL : 0 < L := (by positivity : 0 < q * U).trans_le hl
      have he := setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (hi.mono_set (show Set.Ioc (q * U) L ⊆ Set.Ioi (q * U) from Set.Ioc_subset_Ioi_self))
        (hi.mono_set fun t (ht : t ∈ Set.Ioc L (L + U)) => lt_of_le_of_lt hl ht.1)
      rw [Set.Ioc_union_Ioc_eq_Ioc hl (by linarith)] at he
      rw [Nat.cast_succ, show (m : ℝ) + 1 + q = m + q + 1 by ring,
        show ((m : ℝ) + q + 1) * U = L + U by unfold L; ring, he]
      have next := h.regular hL (by linarith : L ≤ L + U) le_rfl hL (fun _ ht _ => ht.1.le)
      refine (add_le_add ih (next.trans (telescope hu (by linarith [Nat.cast_nonneg (α := ℝ) m])))).trans ?_
      exact le_of_eq (by ring)
  have ht : Tendsto (fun m : ℕ => ((m : ℝ) + q) * U) atTop atTop :=
    (tendsto_atTop_add_const_right atTop q (tendsto_natCast_atTop_atTop (R := ℝ))).atTop_mul_const hu
  refine le_of_tendsto (intervalIntegral_tendsto_integral_Ioi _ hi ht) (Eventually.of_forall fun m => ?_)
  rw [intervalIntegral.integral_of_le (by nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) hu.le])]
  have h0 : 0 < (m : ℝ) + q - 0.5 := by linarith [Nat.cast_nonneg (α := ℝ) m]
  exact (step m).trans (mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by positivity))

end
end Halfspace.Z
