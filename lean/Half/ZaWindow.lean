import Half.ZaTail

/-! # A first return to the lattice and the parity of a positive peak -/

namespace Halfspace.Z
open Finset Real MeasureTheory Filter X
noncomputable section
variable {n : ℕ} {a : Fin n → ℝ} {e : Fin n} {t U : ℝ}

def residual (a : Fin n → ℝ) (t : ℝ) :=
  (∏ i, cos (t * a i)) / t ^ 2 -
    1 / 2700000 * (exp (-(1 / 8) * D a t ^ 2) / t ^ 2)

def nearest (a : Fin n → ℝ) (t : ℝ) : Fin n → ℤ := fun i => round (t * a i / π)

def err (a : Fin n → ℝ) (t : ℝ) (k : Fin n → ℤ) := t • a - π • kr k

lemma nearest_sq (a : Fin n → ℝ) (t : ℝ) :
    dot (err a t (nearest a t)) (err a t (nearest a t)) = D a t ^ 2 := by
  rw [D_sq_eq, dot_self_eq]
  exact sum_congr rfl fun i _ => by rw [dpi, sq_abs]; rfl

lemma err_ge (a : Fin n → ℝ) (t : ℝ) (k : Fin n → ℤ) :
    D a t ≤ √(dot (err a t k) (err a t k)) := by
  rw [dot_self_eq, D]
  refine sqrt_le_sqrt (sum_le_sum fun i _ => ?_)
  exact (pow_le_pow_left₀ (dpi_nonneg _) (dpi_le_int _ (k i)) 2).trans_eq (sq_abs _)

lemma phi_int (a : Fin n → ℝ) {T : ℝ} (hT : 0 < T) :
    IntegrableOn (fun t => (∏ i, cos (t * a i)) / t ^ 2) (Set.Ioi T) := by
  refine div_sq_integrable_Ioi (by fun_prop) (fun t => ?_) hT
  refine (abs_prod_cos_le a t).trans (exp_le_one_iff.mpr ?_)
  linarith [sq_nonneg (D a t)]

lemma residual_int (a : Fin n → ℝ) {T : ℝ} (hT : 0 < T) :
    IntegrableOn (residual a) (Set.Ioi T) :=
  (phi_int a hT).sub ((tail_integrable a (by norm_num : (0 : ℝ) ≤ 1 / 8) hT).const_mul _)

lemma residual_le (a : Fin n → ℝ) (t : ℝ) :
    residual a t ≤ exp (-(D a t) ^ 2 / 2) / t ^ 2 := by
  unfold residual
  exact (sub_le_self _ (by positivity)).trans (div_le_div_of_nonneg_right
    ((le_abs_self _).trans (abs_prod_cos_le a t)) (sq_nonneg _))

lemma residual_small (ht : 0 < residual a t) : D a t ≤ 6.5 := by
  by_contra! hD
  have h15 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.71)
    (by linarith [exp_one_gt_d9] : 2.71 ≤ exp 1) 15
  rw [← exp_natCast_mul] at h15
  norm_num at h15
  have h : exp (-15) ≤ 1 / 2700000 := by
    rw [exp_neg, one_div, inv_le_inv₀ (exp_pos _) (by norm_num)]
    linarith
  apply ht.not_ge
  rw [residual, sub_nonpos, mul_div_assoc']
  refine div_le_div_of_nonneg_right (((le_abs_self _).trans (abs_prod_cos_le a t)).trans
    (le_trans ?_ (mul_le_mul_of_nonneg_right h (exp_pos _).le))) (sq_nonneg _)
  rw [← exp_add, exp_le_exp]
  nlinarith

lemma residual_even (ht : 0 < residual a t) : (∑ i, nearest a t i) % 2 = 0 := by
  have hp : 0 < ∏ i, cos (t * a i) := by
    by_contra! h
    exact ht.not_ge (sub_nonpos.mpr ((div_nonpos_of_nonpos_of_nonneg h (sq_nonneg t)).trans
      (by positivity)))
  have hprod (s : Finset (Fin n)) :
      ∏ i ∈ s, cos (dpi (t * a i)) =
        (-1 : ℝ) ^ (∑ i ∈ s, nearest a t i) * ∏ i ∈ s, cos (t * a i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [prod_insert hi, sum_insert hi, prod_insert hi, ih, zpow_add₀ (by norm_num),
        dpi, cos_abs, mul_comm π, cos_sub_int_mul_pi]
      unfold nearest
      ring
  by_contra h
  have ho : Odd (∑ i, nearest a t i) := by rw [Int.odd_iff]; omega
  have h1 := hprod univ
  simp only [← abs_cos_dpi, ← abs_prod, abs_of_pos hp, ho.neg_one_zpow] at h1
  linarith

structure Normal (a : Fin n → ℝ) (e : Fin n) : Prop where
  unit : ∑ i, a i ^ 2 = 1
  nn : ∀ i, 0 ≤ a i
  cap : ∀ i, a i ≤ 0.074
  ordinary : ∀ i, i ≠ e → a i ≤ 1 / 3000
  fourth : ∑ i, a i ^ 4 ≤ 0.000031
  free : ∀ x, lin a x ≠ 0

/-- The ordinary coordinates alone prevent a return before 9400. -/
lemma Normal.ordinary_dist (h : Normal a e) {c : ℝ} (hc : 0 ≤ c) (hct : c ≤ t)
    (ht : t + c ≤ 3000 * π) : 0.994 * c ^ 2 ≤ D a t ^ 2 := by
  have hi (i : Fin n) (hne : i ≠ e) : c * a i ≤ dpi (t * a i) := by
    have ha := h.nn i
    unfold dpi
    generalize round (t * a i / π) = j
    rcases le_or_gt j 0 with hj | hj
    · have hj' : (j : ℝ) ≤ 0 := by exact_mod_cast hj
      exact le_trans (by nlinarith [mul_nonpos_of_nonneg_of_nonpos pi_pos.le hj'] :
        c * a i ≤ t * a i - π * j) (le_abs_self _)
    have hj' : (1 : ℝ) ≤ j := by exact_mod_cast (show (1 : ℤ) ≤ j by omega)
    have hsum := mul_le_mul ht (h.ordinary i hne) ha (by positivity)
    exact le_trans (by linarith [mul_le_mul_of_nonneg_left hj' pi_pos.le] :
      c * a i ≤ -(t * a i - π * j)) (neg_le_abs _)
  have hh : 0.994 ≤ ∑ i ∈ univ.erase e, a i ^ 2 := by
    have he := add_sum_erase univ (fun i => a i ^ 2) (mem_univ e)
    rw [h.unit] at he
    linarith [pow_le_pow_left₀ (h.nn e) (h.cap e) 2]
  rw [D_sq_eq]
  refine (mul_le_mul_of_nonneg_right hh (sq_nonneg _)).trans ?_
  rw [sum_mul]
  refine le_trans (sum_le_sum fun i hi' => ?_) (sum_le_sum_of_subset_of_nonneg
    (subset_univ (univ.erase e)) (fun i _ _ => sq_nonneg (dpi (t * a i))))
  rw [mul_comm, ← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg hc (h.nn _)) (hi i (mem_erase.mp hi').1) 2

structure Window (a : Fin n → ℝ) (e : Fin n) (U : ℝ) : Prop extends Normal a e where
  large : 9400 ≤ U
  sep : ∀ t, 14 ≤ t → t < U → 13 < D a t

lemma Window.pos (h : Window a e U) : 0 < U := by linarith [h.large]

lemma Window.close (h : Window a e U) {s : ℝ} (ht : 0 < residual a t)
    (hs : 0 < residual a s) (hd : |t - s| < U) : |t - s| ≤ 14 := by
  have he : D a |t - s| ≤ 13 := by
    have hh := D_sub_le a t s
    rcases abs_choice (t - s) with e | e
    · rw [e]; linarith [residual_small ht, residual_small hs]
    · rw [e, D_neg_eq]; linarith [residual_small ht, residual_small hs]
  exact le_of_not_gt fun hc => (h.sep _ hc.le hd).not_ge he

lemma Normal.window (h : Normal a e) {A : ℝ} (hA : 0 < A) (ha : ∀ i, a i ≤ A)
    (hb : 0 < ∑ i, a i ^ 4) :
    ∃ U, Window a e U ∧ max 3000 (1 / A) ≤ U ∧
      (D a U ≤ 13 ∨ 49 ≤ U ^ 2 * ∑ i, a i ^ 4) := by
  set T := max 3000 (1 / A)
  set β := ∑ i, a i ^ 4
  set S := {t : ℝ | T ≤ t ∧ (D a t ≤ 13 ∨ 9400 ≤ t ∧ 49 ≤ t ^ 2 * β)}
  have hclosed : IsClosed S := isClosed_Ici.inter
    ((isClosed_le (continuous_D a) continuous_const).union
      (isClosed_Ici.inter (isClosed_le continuous_const (show Continuous (fun t : ℝ => t ^ 2 * β) by fun_prop))))
  have hne : S.Nonempty := by
    set r := max T (max 9400 (√(49 / β)))
    refine ⟨r, le_max_left _ _, Or.inr ⟨(le_max_left _ _).trans (le_max_right _ _), ?_⟩⟩
    rw [← div_le_iff₀ hb, ← Real.sqrt_le_left (show 0 ≤ r by unfold r; positivity)]
    · exact (le_max_right _ _).trans (le_max_right _ _)
  have hl : BddBelow S := ⟨T, fun _ ht => ht.1⟩
  set U := sInf S
  have hm : U ∈ S := hclosed.csInf_mem hne hl
  have low (t : ℝ) (ht : 14 ≤ t) (hu : t ≤ 9400) : 13 < D a t := by
    have hs := h.ordinary_dist (by norm_num) ht (by linarith [pi_gt_d2])
    nlinarith [zero_le_D a t]
  refine ⟨U, ⟨h, ?_, ?_⟩, hm.1, hm.2.imp_right And.right⟩
  · rcases hm.2 with hd | hd
    · exact le_of_not_gt fun hu => hd.not_gt (low U (by linarith [le_max_left (3000 : ℝ) (1/A), hm.1]) hu.le)
    · exact hd.1
  intro t ht ht'
  by_cases ht0 : t ≤ 9400
  · exact low t ht ht0
  by_cases ht1 : t ≤ 1 / A
  · rw [D_small a h.unit, abs_of_pos (by linarith : 0 < t)]
    · linarith
    intro i
    rw [abs_mul, abs_of_pos (by linarith : 0 < t), abs_of_nonneg (h.nn i)]
    refine (mul_le_mul ht1 (ha i) (h.nn _) (by positivity)).trans ?_
    rw [div_mul_cancel₀ _ hA.ne']
    linarith [pi_gt_three]
  exact lt_of_not_ge fun hd => ht'.not_ge (csInf_le hl
    (show t ∈ S from ⟨max_le (by linarith) (by linarith), Or.inl hd⟩))

end
end Halfspace.Z
