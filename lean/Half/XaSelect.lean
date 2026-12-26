import Half.XaWindow

/-! # Selection of an early or a late resonance -/

namespace Halfspace.X
open Real Finset MeasureTheory Filter

variable {n : ℕ} {a : Fin n → ℝ} {A U : ℝ}

lemma telescope {u x : ℝ} (hu : 0 < u) (hx : 0 ≤ x) :
    2.54 / ((x + 2) * u) ^ 2 ≤
      2.54 / u ^ 2 * (1 / (x + 1.5) - 1 / (x + 1 + 1.5)) := by
  field_simp
  nlinarith [sq_nonneg x]

lemma Window.rest (h : Window a A U) :
    ∫ t in Set.Ioi (2 * U), remTail a t ≤ 2.54 / U ^ 2 * (2 / 3) := by
  have hu : 0 < U := by linarith [h.start, h.large]
  have hi := remTail_int a (show 0 < 2 * U by positivity)
  have step (m : ℕ) : ∫ t in Set.Ioc (2 * U) ((m + 2 : ℝ) * U), remTail a t ≤
      2.54 / U ^ 2 * (2 / 3 - 1 / ((m : ℝ) + 1.5)) := by
    induction m with
    | zero => norm_num
    | succ m ih =>
      set L := ((m : ℝ) + 2) * U
      have hl : 2 * U ≤ L := by unfold L; nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) hu.le]
      have hl' : U ≤ L := by linarith
      have e := setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (hi.mono_set (show Set.Ioc (2 * U) L ⊆ Set.Ioi (2 * U) from Set.Ioc_subset_Ioi_self))
        (hi.mono_set fun t (ht : t ∈ Set.Ioc L (L + U)) => lt_of_le_of_lt hl ht.1)
      rw [Set.Ioc_union_Ioc_eq_Ioc hl (by linarith)] at e
      rw [Nat.cast_succ, show ((m : ℝ) + 1 + 2) * U = L + U by unfold L; ring, e]
      have next := h.regular hl' (hu.trans_le hl') (fun _ ht _ => ht.1.le)
      refine (add_le_add ih (next.trans (telescope hu (Nat.cast_nonneg m)))).trans ?_
      exact le_of_eq (by ring)
  have ht : Tendsto (fun m : ℕ => ((m : ℝ) + 2) * U) atTop atTop :=
    (tendsto_atTop_add_const_right atTop 2 (tendsto_natCast_atTop_atTop (R := ℝ))).atTop_mul_const hu
  refine le_of_tendsto (intervalIntegral_tendsto_integral_Ioi _ hi ht) (Eventually.of_forall fun m => ?_)
  rw [intervalIntegral.integral_of_le (by nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) hu.le])]
  exact (step m).trans (mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by positivity))

lemma Window.total (h : Window a A U) {B : ℝ}
    (hfirst : ∫ t in Set.Ioc U (U + U), remTail a t ≤ B / U ^ 2) :
    ∫ t in Set.Ioi (1 / A), remTail a t ≤ (B + 2.54 * (2 / 3)) / U ^ 2 := by
  have hu : 0 < U := by linarith [h.start, h.large]
  have hi := remTail_int a (show 0 < 1 / A by linarith [h.large])
  have hj := remTail_int a hu
  have e1 := setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
    (hi.mono_set (show Set.Ioc (1 / A) U ⊆ Set.Ioi (1 / A) from Set.Ioc_subset_Ioi_self)) hj
  have e2 := setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
    (hj.mono_set (show Set.Ioc U (U + U) ⊆ Set.Ioi U from Set.Ioc_subset_Ioi_self))
    (remTail_int a (show 0 < U + U by positivity))
  rw [Set.Ioc_union_Ioi_eq_Ioi h.start] at e1
  rw [Set.Ioc_union_Ioi_eq_Ioi (by linarith)] at e2
  have h0 : ∫ t in Set.Ioc (1 / A) U, remTail a t ≤ 0 := by
    rw [integral_Ioc_eq_integral_Ioo]
    exact setIntegral_nonpos measurableSet_Ioo fun t ht => remTail_nonpos (by linarith [h.sep t ht.1.le ht.2])
  have hr := h.rest
  rw [two_mul] at hr
  rw [e1, e2, add_div, mul_div_right_comm]
  linarith

lemma Window.far (h : Window a A U) (h4 : A ^ 4 ≤ ∑ i, a i ^ 4)
    (h2 : ∑ i, a i ^ 4 ≤ A ^ 2) {B : ℝ}
    (hfirst : ∫ t in Set.Ioc U (U + U), remTail a t ≤ B / U ^ 2)
    (hb : B + 2.54 * (2 / 3) ≤ 0.1 * (√(∑ i, a i ^ 4) * U) ^ 2) :
    2 / π + 1 / 10 ^ 7 * ∑ i, a i ^ 4 ≤ W a := by
  have hu : 0 < U := by linarith [h.start, h.large]
  have hs : A ≤ 0.0002 := by linarith [h.small]
  have h8 := tail_eighth a h.unit h.pos h.bound hs h4 h2
  have h0 : 0 ≤ ∑ i, a i ^ 4 := sum_nonneg fun i _ => by positivity
  have hr := h.total hfirst
  have hT : 0 < 1 / A := by linarith [h.large]
  have hi := tail_integrable a (by norm_num : (0 : ℝ) ≤ 1 / 2) hT
  simp only [gauss_form] at hi
  unfold remTail at hr
  rw [integral_sub hi ((tail_integrable a (by norm_num : (0 : ℝ) ≤ 1 / 8) hT).const_mul _),
    integral_const_mul] at hr
  have h3 : (B + 2.54 * (2 / 3)) / U ^ 2 ≤ 0.1 * ∑ i, a i ^ 4 := by
    rw [div_le_iff₀ (by positivity)]
    rw [mul_pow, sq_sqrt h0] at hb
    linarith
  exact far_gain a h.unit h.pos h.bound hs h2 (by linarith)

/-- Early and late hits. In the late case U is retained to establish the gap after rounding. -/
def Hit (a : Fin n → ℝ) (A t : ℝ) : Prop :=
  (1 / A ≤ t ∧ D a t ≤ 10 ∧ √(∑ i, a i ^ 4) * t ≤ 5.8) ∨
  ∃ U, Window a A U ∧ 5.8 ≤ √(∑ i, a i ^ 4) * U ∧ √(∑ i, a i ^ 4) * U ≤ 7 ∧
    t ∈ Set.Icc U (1.4 * U) ∧ D a t ≤ 1

theorem select (ha : ∑ i, a i ^ 2 = 1) (hd : ∀ i, |a i| ≤ A)
    (hA : 0 < A) (hs : A ≤ 0.00013) (h4 : A ^ 4 ≤ ∑ i, a i ^ 4)
    (h2 : ∑ i, a i ^ 4 ≤ A ^ 2) :
    2 / π + 1 / 10 ^ 7 * ∑ i, a i ^ 4 ≤ W a ∨ ∃ t, Hit a A t := by
  set b := √(∑ i, a i ^ 4)
  have hb : 0 < b := sqrt_pos.mpr ((by positivity : 0 < A ^ 4).trans_le h4)
  set S := {t : ℝ | 1 / A ≤ t ∧ (D a t ≤ 10 ∨ 7 ≤ b * t)}
  have hclosed : IsClosed S := isClosed_Ici.inter
    ((isClosed_le (continuous_D a) continuous_const).union
      (isClosed_le continuous_const (continuous_const.mul continuous_id)))
  have hne : S.Nonempty := by
    refine ⟨max (1 / A) (7 / b), le_max_left _ _, Or.inr ?_⟩
    rw [mul_comm, ← div_le_iff₀ hb]
    exact le_max_right _ _
  have hl : BddBelow S := ⟨1 / A, fun _ ht => ht.1⟩
  set U := sInf S
  have hm : U ∈ S := hclosed.csInf_mem hne hl
  have hw : Window a A U := ⟨ha, hd, hA, hs, hm.1, fun t ht ht' =>
    lt_of_not_ge fun h => ht'.not_ge (csInf_le hl (show t ∈ S from ⟨ht, Or.inl h⟩))⟩
  have hu : 0 < U := by linarith [hw.start, hw.large]
  by_cases h7 : 7 ≤ b * U
  · left
    exact hw.far h4 h2 (hw.regular le_rfl hu (fun _ ht _ => ht.1.le))
      (by nlinarith [pow_le_pow_left₀ (by norm_num) h7 2])
  have hdu : D a U ≤ 10 := hm.2.resolve_right h7
  rcases le_total (b * U) 5.8 with h | h
  · exact Or.inr ⟨U, Or.inl ⟨hm.1, hdu, h⟩⟩
  by_cases hx : ∃ t ∈ Set.Icc U (1.4 * U), D a t ≤ 1
  · obtain ⟨t, ht, ht'⟩ := hx
    exact Or.inr ⟨t, Or.inr ⟨U, hw, h, le_of_not_ge h7, ht, ht'⟩⟩
  left
  push Not at hx
  exact hw.far h4 h2 (hw.first hx) (by nlinarith [pow_le_pow_left₀ (by norm_num) h 2])

end Halfspace.X
