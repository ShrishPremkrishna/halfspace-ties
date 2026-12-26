import Half.Cube

/-! # Removing large coordinates in blocks -/

namespace Halfspace.R
open Finset Real
noncomputable section
variable {n : ℕ} (a : Fin n → ℝ) (r : ℝ)

def energy (T : Finset (Fin n)) := ∑ i ∈ T, a i ^ 2

lemma energy_nn (T : Finset (Fin n)) : 0 ≤ energy a T :=
  sum_nonneg fun _ _ => sq_nonneg _

lemma energy_mono {T S : Finset (Fin n)} (h : T ⊆ S) : energy a T ≤ energy a S :=
  sum_le_sum_of_subset_of_nonneg h fun _ _ _ => sq_nonneg _

def small (T : Finset (Fin n)) := ∀ i ∈ T, r ^ 8 * a i ^ 2 ≤ energy a T

lemma peel (k : ℕ) (S : Finset (Fin n)) :
    ∃ T ⊆ S, S.card ≤ T.card + k ∧
      (small a r T ∨ (k : ℝ) * energy a T ≤ r ^ 8 * (energy a S - energy a T)) := by
  induction k generalizing S with
  | zero => exact ⟨S, Subset.rfl, by simp, Or.inr (by simp)⟩
  | succ k ih =>
    by_cases hs : small a r S
    · exact ⟨S, Subset.rfl, by omega, Or.inl hs⟩
    unfold small at hs
    push Not at hs
    obtain ⟨i, hi, hbig⟩ := hs
    obtain ⟨T, ht, hc, h⟩ := ih (S.erase i)
    have hts := ht.trans (erase_subset i S)
    refine ⟨T, hts, by have := card_erase_add_one hi; omega, h.imp_right fun he => ?_⟩
    have hE : energy a (S.erase i) + a i ^ 2 = energy a S :=
      sum_erase_add _ _ hi
    rw [Nat.cast_succ]
    linarith [energy_mono a hts, congrArg (fun z => r ^ 8 * z) hE]

def near (w : ℝ) (x : Cube n) : ℝ := if |lin a x| ≤ w then 1 else 0

lemma halve (i : Fin n) {w W : ℝ} (hw : w < |a i|) (hW : w + 2 * |a i| ≤ W) :
    2 * Ex (near a w) ≤ Ex (near a W) := by
  rw [two_mul, ← Ex_add]
  have hp (x : Cube n) : near a w x + near a w (fl i x) ≤ near a W x := by
    have hd : |lin a x - lin a (fl i x)| = 2 * |a i| := by
      rw [lin_fl, sub_sub_cancel, abs_mul, abs_mul, abs_sg, mul_one, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    have h1 := abs_sub (lin a x) (lin a (fl i x))
    have h2 := abs_add_le (lin a x - lin a (fl i x)) (lin a (fl i x))
    rw [sub_add_cancel] at h2
    unfold near
    split_ifs <;> linarith [abs_nonneg (a i)]
  exact (show Ex (fun x => near a w x + near a w x) = Ex (fun x => near a w x + near a w (fl i x)) by
    rw [Ex_add, Ex_add, Ex_equiv]).le.trans (Ex_mono hp)

def width (S : Finset (Fin n)) := 4 * r * √(energy a S)

lemma block (hr : 1 ≤ r) (k : ℕ) (hk : (k : ℝ) = 16 * r ^ 18)
    (S : Finset (Fin n)) :
    ∃ T ⊆ S, S.card ≤ T.card + k ∧ (small a r T ∨
      (16 * r ^ 10 * energy a T ≤ energy a S ∧
       2 * Ex (near a (width a r T)) ≤ Ex (near a (width a r S)))) := by
  by_cases hs : small a r S
  · exact ⟨S, Subset.rfl, by omega, Or.inl hs⟩
  obtain ⟨T, ht, hc, h⟩ := peel a r k S
  refine ⟨T, ht, hc, ?_⟩
  unfold small at hs
  push Not at hs
  obtain ⟨i, hi, hbig⟩ := hs
  refine h.imp_right fun he => ?_
  have hr0 : 0 < r := by linarith
  have hE : 16 * r ^ 10 * energy a T ≤ energy a S := by
    apply le_of_mul_le_mul_left _ (show 0 < r ^ 8 by positivity)
    rw [hk] at he
    linarith [mul_nonneg (show 0 ≤ r ^ 8 by positivity) (energy_nn a T)]
  have hw : width a r T < |a i| := by
    apply lt_of_pow_lt_pow_left₀ 2 (abs_nonneg _)
    rw [width, mul_pow, sq_sqrt (energy_nn a _), sq_abs]
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ r ^ 8 by positivity)
    linarith
  have hb : |a i| ≤ √(energy a S) := by
    rw [← sqrt_sq_eq_abs]
    exact sqrt_le_sqrt (single_le_sum (f := fun i => a i ^ 2) (fun _ _ => sq_nonneg _) hi)
  refine ⟨hE, halve a i hw ?_⟩
  unfold width at *
  nlinarith [sqrt_nonneg (energy a S)]

lemma selection (p : ℕ) (hr : 1 ≤ r) (k : ℕ) (hk : (k : ℝ) = 16 * r ^ 18)
    (hp : 0 < p) :
    ∃ T : Finset (Fin n), Tᶜ.card ≤ k * p ∧ (small a r T ∨
      (16 * r ^ 10 * energy a T ≤ energy a univ ∧
      (p : ℝ) * Ex (near a (width a r T)) ≤ 1)) := by
  induction p, hp using Nat.le_induction with
  | base =>
    obtain ⟨T, -, hc, h⟩ := block a r hr k hk univ
    refine ⟨T, by rw [card_univ] at hc; rw [card_compl, Nat.mul_succ, Nat.mul_zero]; omega, h.imp_right fun he => ⟨he.1, ?_⟩⟩
    rw [Nat.cast_one, one_mul, ← Ex_const (n := n) 1]
    exact Ex_mono fun x => by unfold near; split <;> norm_num
  | succ p hp ih =>
    obtain ⟨S, hs, h⟩ := ih
    rcases h with h | ⟨-, h⟩
    · exact ⟨S, by rw [Nat.mul_succ]; omega, Or.inl h⟩
    obtain ⟨T, -, hc, ht⟩ := block a r hr k hk S
    rw [card_compl] at hs
    refine ⟨T, by rw [card_compl, Nat.mul_succ]; omega, ht.imp_right fun he =>
      ⟨he.1.trans (energy_mono a (subset_univ _)), ?_⟩⟩
    have hp' : 1 ≤ (p : ℝ) := by exact_mod_cast hp
    have h0 : 0 ≤ Ex (near a (width a r T)) :=
      Ex_nonneg fun x => by unfold near; split <;> norm_num
    rw [Nat.cast_succ]
    nlinarith [mul_le_mul_of_nonneg_left he.2 (by linarith : 0 ≤ (p : ℝ))]

end
end Halfspace.R
