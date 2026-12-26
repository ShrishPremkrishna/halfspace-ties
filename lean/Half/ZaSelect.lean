import Half.ZaIntegral

/-! # The alternative between an early return and a late even contact -/

namespace Halfspace.Z
open Finset Real MeasureTheory Filter X
noncomputable section
variable {n : ℕ} {a : Fin n → ℝ} {e : Fin n} {U T : ℝ}

def Small (a : Fin n → ℝ) (T : ℝ) : Prop :=
  ∫ t in Set.Ioi T, residual a t ≤ 0.103 * ∑ i, a i ^ 4

structure Early (a : Fin n → ℝ) (e : Fin n) (U : ℝ) : Prop extends Window a e U where
  hit : D a U ≤ 13
  low : U ^ 2 * (∑ i, a i ^ 4) ≤ 3.3 * π ^ 2

structure Late (a : Fin n → ℝ) (e : Fin n) (U : ℝ) : Prop extends Window a e U where
  high : 3.3 * π ^ 2 ≤ U ^ 2 * ∑ i, a i ^ 4
  low : U ^ 2 * (∑ i, a i ^ 4) ≤ 49
  hit : ∃ t ∈ Set.Icc U (1.45 * U), ∃ k : Fin n → ℤ, (∑ i, k i) % 2 = 0 ∧
    √(dot (err a t k) (err a t k)) ≤ 1.25

lemma Window.suffices (h : Window a e U) (ht : 14 ≤ T) (ht' : T ≤ U)
    {q B : ℝ} (hq : 1 ≤ q)
    (hfirst : ∫ t in Set.Ioc U (q * U), residual a t ≤ B / U ^ 2)
    (hb : B + 2.52 * (1 / (q - 0.5)) ≤ 0.103 * (U ^ 2 * ∑ i, a i ^ 4)) : Small a T := by
  have hu := h.pos
  have hq0 : 0 < q := by linarith
  have hi := residual_int a (show 0 < T by linarith)
  have hj := residual_int a hu
  have e1 := setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
    (hi.mono_set (show Set.Ioc T U ⊆ Set.Ioi T from Set.Ioc_subset_Ioi_self)) hj
  have e2 := setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
    (hj.mono_set (show Set.Ioc U (q * U) ⊆ Set.Ioi U from Set.Ioc_subset_Ioi_self))
    (residual_int a (show 0 < q * U by positivity))
  rw [Set.Ioc_union_Ioi_eq_Ioi ht'] at e1
  rw [Set.Ioc_union_Ioi_eq_Ioi (by nlinarith)] at e2
  have h0 : ∫ t in Set.Ioc T U, residual a t ≤ 0 := by
    rw [integral_Ioc_eq_integral_Ioo]
    refine setIntegral_nonpos measurableSet_Ioo fun t h' => le_of_not_gt fun hp => ?_
    linarith [residual_small hp, h.sep t (ht.trans h'.1.le) h'.2]
  rw [Small, e1, e2]
  refine (add_le_add h0 (add_le_add hfirst (h.rest (q := q) (by linarith)))).trans ?_
  rw [zero_add, div_mul_eq_mul_div, ← add_div, div_le_iff₀ (by positivity)]
  linarith

lemma Window.contact (h : Window a e U) (ht : 14 ≤ T) (ht' : T ≤ U)
    (hbig : ¬Small a T) (hhigh : 3.3 * π ^ 2 ≤ U ^ 2 * ∑ i, a i ^ 4)
    (hlow : U ^ 2 * (∑ i, a i ^ 4) ≤ 49) : Late a e U := by
  have hu := h.pos
  refine ⟨h, hhigh, hlow, ?_⟩
  by_contra! hn
  apply hbig
  refine h.suffices ht ht' (q := 2) (B := 0.62 * 2.52) (by norm_num) ?_
    (by nlinarith [pi_gt_d2])
  by_cases hp : ∃ r ∈ Set.Ioc U (2 * U), 0 < residual a r ∧ r ≤ 1.4 * U
  · obtain ⟨r, hr, hp, hr'⟩ := hp
    obtain ⟨s, hs⟩ := h.center hp
    have hnear := abs_le.mp hs.near
    have hd : 1.25 ≤ gamma a s := by
      rcases lt_or_ge s U with hl | hl
      · exact le_trans (by linarith [h.sep s (by linarith [hr.1, h.large]) hl] : 1.25 ≤ D a s)
          (gamma_ge _ _)
      exact le_gamma fun k hk => (hn s ⟨hl, by linarith [h.large]⟩ k hk).le
    have hi := h.sharp hu (by linarith) (by linarith) hu (fun _ ht _ => ht.1.le)
      hr hs (by norm_num : (0 : ℝ) < 0.455) (by norm_num) (by norm_num : (0 : ℝ) ≤ 2.64)
      (by linarith [pi_lt_d4]) (by linarith [pow_le_pow_left₀ (h.nn e) (h.cap e) 2])
    have hg : exp (-0.455 * gamma a s ^ 2) ≤ 0.59 := by
      rw [neg_mul, exp_neg, inv_le_comm₀ (exp_pos _) (by norm_num)]
      linarith [add_one_le_exp (0.455 * gamma a s ^ 2), pow_le_pow_left₀ (by norm_num) hd 2]
    exact hi.trans (div_le_div_of_nonneg_right (by linarith) (sq_nonneg _))
  push Not at hp
  have hi := h.regular hu (by linarith : U ≤ 2 * U) (by linarith)
    (by positivity : 0 < 1.4 * U) (fun t ht hp' => (hp t ht hp').le)
  refine hi.trans ?_
  field_simp
  norm_num

theorem Normal.select (h : Normal a e) {A : ℝ} (hA : 0 < A) (ha : ∀ i, a i ≤ A)
    (hb : 0 < ∑ i, a i ^ 4) (hbig : ¬Small a (max 3000 (1 / A))) :
    ∃ U, max 3000 (1 / A) ≤ U ∧ (Early a e U ∨ Late a e U) := by
  obtain ⟨U, hw, ht, hx⟩ := h.window hA ha hb
  have hu := hw.pos
  have ht0 : 14 ≤ max 3000 (1 / A) := le_max_of_le_left (by norm_num)
  have hlow : U ^ 2 * (∑ i, a i ^ 4) < 49 := by
    by_contra! hhigh
    apply hbig
    exact hw.suffices ht0 ht (q := 2) (by norm_num)
      (hw.regular hu (by linarith) (by linarith) hu (fun _ ht _ => ht.1.le)) (by linarith)
  refine ⟨U, ht, ?_⟩
  rcases le_total (U ^ 2 * ∑ i, a i ^ 4) (3.3 * π ^ 2) with hh | hh
  · exact Or.inl ⟨hw, hx.resolve_right hlow.not_ge, hh⟩
  exact Or.inr (hw.contact ht0 ht hbig hh hlow.le)

end
end Halfspace.Z
