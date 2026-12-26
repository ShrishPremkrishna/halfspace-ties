import Half.RGlue
import Half.XMain

/-! # Accounting for the number of bits and the loss in fourth powers -/

namespace Halfspace.R
open Real Finset
variable {n : ℕ} {c : ℝ}

lemma fourth (r : ℝ) (hr : 1 ≤ r) (v : Fin n → ℝ) (hv : dot v v ≤ 1)
    (h : (∀ i, r ^ 8 * v i ^ 2 ≤ dot v v) ∨ 16 * r ^ 10 * dot v v ≤ 1) :
    ∑ i, v i ^ 4 ≤ 1 / r := by
  have hr0 : 0 < r := by linarith
  have hi (i : Fin n) : v i ^ 2 ≤ 1 / r := by
    rw [le_div_iff₀ hr0, mul_comm]
    rcases h with h | h
    · exact (mul_le_mul_of_nonneg_right (le_self_pow₀ hr (by decide : (8:ℕ) ≠ 0))
        (sq_nonneg _)).trans ((h i).trans hv)
    have h10 : r ≤ 16 * r ^ 10 := by
      linarith [le_self_pow₀ hr (by decide : (10:ℕ) ≠ 0)]
    exact (mul_le_mul h10 (sq_le_dot v i) (sq_nonneg _) (by positivity)).trans h
  calc ∑ i, v i ^ 4 ≤ ∑ i, (1 / r) * v i ^ 2 := by
        refine sum_le_sum fun i _ => ?_
        nlinarith [mul_le_mul_of_nonneg_right (hi i) (sq_nonneg (v i))]
    _ ≤ 1 / r := by rw [← mul_sum, ← dot_self_eq]; exact mul_le_of_le_one_right (by positivity) hv

lemma reduction (p : ℕ) (hp : 1 ≤ p) (hc : 0 < c)
    (hg : Gain c (16 * p ^ 20 + p ^ 8 + 1))
    (a : Fin n → ℝ) (ha : ∑ i, a i ^ 2 = 1) (hf : ∀ x, lin a x ≠ 0) :
    2 / π + c * ∑ i, a i ^ 4 ≤ W a + 82 / (p : ℝ) + c * (1 / (p : ℝ)) := by
  let r : ℝ := p
  have hr : 1 ≤ r := by unfold r; exact_mod_cast hp
  obtain ⟨T, hcT, hd⟩ := selection a r (p ^ 2) hr (16 * p ^ 18) (by unfold r; push_cast; rfl)
    (by positivity)
  let H := {i : Fin n // i ∉ T}
  let k := Fintype.card H
  let e : Fin k ⊕ Fin T.card ≃ Fin n :=
    (Equiv.sumComm _ _).trans ((Equiv.sumCongr T.equivFin.symm (Fintype.equivFin H).symm).trans
      (Equiv.sumCompl fun i => i ∈ T))
  let h := fun i => a (e (.inl i))
  let v := fun j => a (e (.inr j))
  have hk : k + T.card = n := by simpa using Fintype.card_congr e
  rw [card_compl, Fintype.card_fin, show 16 * p ^ 18 * p ^ 2 = 16 * p ^ 20 by ring] at hcT
  have hn : k + p ^ 8 + 1 ≤ 16 * p ^ 20 + p ^ 8 + 1 := by omega
  have hu : dot h h + dot v v = 1 := by
    rw [dot_self_eq, dot_self_eq]
    exact (sum_split e a 2).symm.trans ha
  have hE : energy a T = dot v v := by
    rw [dot_self_eq]
    change energy a T = ∑ j, a (T.equivFin.symm j) ^ 2
    rw [Equiv.sum_comp T.equivFin.symm (fun i : T => a i ^ 2), sum_coe_sort T (fun i => a i ^ 2)]
    rfl
  have ht : (∀ i, r ^ 8 * v i ^ 2 ≤ dot v v) ∨
      (16 * r ^ 10 * dot v v ≤ 1 ∧
      r ^ 2 * Ex (fun x => Ex fun y =>
        if |lin h x + lin v y| ≤ 4 * r * √(dot v v) then 1 else (0:ℝ)) ≤ 1) := by
    rcases hd with hd | ⟨hd, hb⟩
    · left
      intro i
      rw [← hE]
      exact hd _ (T.equivFin.symm i).property
    right
    have he : energy a univ = 1 := ha
    rw [he, hE] at hd
    refine ⟨hd, ?_⟩
    rw [Y.Ex_join e, Nat.cast_pow] at hb
    simp only [near, width, hE, Y.lin_join] at hb
    exact hb
  have h4 := fourth r hr v (by linarith [dot_self_nonneg h]) (ht.imp_right And.left)
  have h0 : ∀ x y, lin h x + lin v y ≠ 0 := fun x y => by
    have hz := hf (Y.join e (x,y))
    rw [Y.lin_join] at hz
    exact hz
  have hw := glue hc hg hn hr (by unfold r; push_cast; rfl) h v hu h0 (ht.imp_right And.right)
  have he : W a = blocks h v := Y.W_join e a
  rw [he, sum_split e a 4]
  change 2 / π + c * ((∑ i, h i ^ 4) + ∑ i, v i ^ 4) ≤ blocks h v + 82 / r + c * (1 / r)
  linarith [mul_le_mul_of_nonneg_left h4 hc.le]

lemma loss (hc : 0 < c) {p : ℕ} (hp : p = 10 ^ 40 * (⌈1 / c⌉₊ + 1))
    {F : ℝ} (hf : (1 / 10 ^ 9 : ℝ) ^ 4 ≤ F) :
    82 / (p : ℝ) + c * (1 / (p : ℝ)) ≤ c / 2 * F := by
  have he : (p : ℝ) = 10 ^ 40 * ((⌈1 / c⌉₊ : ℝ) + 1) := by rw [hp]; push_cast; norm_num
  have h1 := (div_le_iff₀ hc).mp (Nat.le_ceil (1 / c))
  have h2 : 10 ^ 40 * (1 + c) ≤ (p : ℝ) * c := by rw [he]; linarith
  have hp0 : 0 < (p : ℝ) := by rw [he]; positivity
  rw [← mul_div_assoc, ← add_div, div_le_iff₀ hp0]
  linarith [mul_le_mul_of_nonneg_left hf (mul_pos hp0 hc).le]

lemma homogeneous (hc : 0 < c) {p : ℕ} (hp : p = 10 ^ 40 * (⌈1 / c⌉₊ + 1))
    (hg : Gain c (16 * p ^ 20 + p ^ 8 + 1))
    (n : ℕ) (a : Fin n → ℝ) (ha : ∑ i, a i ^ 2 = 1) (hf : ∀ x, lin a x ≠ 0) :
    2 / π + min (c / 2) (1 / 10 ^ 7) * ∑ i, a i ^ 4 ≤ W a := by
  have h4 : 0 ≤ ∑ i, a i ^ 4 := by positivity
  by_cases hd : ∀ i, |a i| ≤ 1 / 10 ^ 9
  · exact le_trans (add_le_add_right (mul_le_mul_of_nonneg_right (min_le_right _ _) h4) _)
      (regular_halfspaces_explicit n a ha hd hf)
  push Not at hd
  obtain ⟨i, hi⟩ := hd
  have hq : (1 / 10 ^ 9 : ℝ) ^ 4 ≤ ∑ i, a i ^ 4 := by
    refine le_trans ?_ (single_le_sum (f := fun j => a j ^ 4) (fun _ _ => by positivity) (mem_univ i))
    simpa only [show (4:ℕ) = 2 * 2 by decide, pow_mul, sq_abs] using pow_le_pow_left₀ (by norm_num) hi.le 4
  have h := reduction p (by rw [hp]; exact Nat.one_le_iff_ne_zero.mpr (by positivity)) hc hg a ha hf
  have hl := loss hc hp hq
  linarith [mul_le_mul_of_nonneg_right (min_le_left (c / 2) (1 / 10 ^ 7)) h4]

end Halfspace.R
