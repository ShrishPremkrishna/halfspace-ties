import Half.YaAffine
import Half.TieTools

/-! # Strict majority agreement under a perturbation in the sum norm -/

namespace Halfspace.Y
open Real Finset
variable {m n : ℕ}

lemma level_lower (k : Option (Fin m) → ℝ)
    (hk : ∀ i, k i = 0 ∨ k i = 1 ∨ k i = -1)
    (hn : ∑ i, |k i| = n) (x : Cube m) (hx : k none + lin (fun i => k (some i)) x ≠ 0) :
    (if Even n then 2 else 1 : ℝ) ≤ |k none + lin (fun i => k (some i)) x| := by
  let y : Option (Fin m) → Bool := fun i => i.elim true x
  have hh (i) : ∃ j : ℤ, k i * sg (y i) - |k i| = 2 * j := by
    rcases hk i with h | h | h <;> cases hy : y i <;>
      first | (refine ⟨0, ?_⟩; norm_num [h, sg]; done) | (refine ⟨-1, ?_⟩; norm_num [h, sg])
  choose j hj using hh
  have hsum := sum_congr (s₁ := univ) rfl (fun i _ => hj i)
  rw [sum_sub_distrib, hn, ← mul_sum, ← Int.cast_sum, Fintype.sum_option] at hsum
  set z : ℤ := n + 2 * ∑ i, j i
  have he : k none + lin (fun i => k (some i)) x = z := by
    have h1 : sg (y none) = 1 := rfl
    rw [h1, mul_one] at hsum
    unfold z
    rw [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat]
    change k none + lin (fun i => k (some i)) x - n = _ at hsum
    linarith
  rw [he] at hx ⊢
  have hne : z ≠ 0 := by exact_mod_cast hx
  split_ifs with h
  · obtain ⟨i, hi⟩ := h
    have h2 : (2 : ℤ) ≤ |z| := by rw [le_abs]; unfold z at *; omega
    exact_mod_cast h2
  · exact_mod_cast Int.one_le_abs hne

lemma radius_agree (k : Option (Fin m) → ℝ) (c : Fin m → ℝ) (t b r : ℝ)
    (hk : ∀ i, k i = 0 ∨ k i = 1 ∨ k i = -1)
    (hn : ∑ i, |k i| = n) (hr : 0 < r)
    (hs : |t| + ∑ i, |c i| < r * (if Even n then 2 else 1)) (x : Cube m) :
    let K := k none + lin (fun i => k (some i)) x
    let a := r • (fun i => k (some i)) + c
    let s := t - r * k none
    K ≠ 0 → (if lin a x = s then b else Real.sign (lin a x - s)) = Real.sign K := by
  intro K a s hK
  have h1 := mul_le_mul_of_nonneg_left (level_lower k hk hn x hK) hr.le
  have h2 : |lin c x - t| < r * |K| := (abs_sub _ _).trans_lt
    (lt_of_le_of_lt (by linarith [lin_abs_le c x] : |lin c x| + |t| ≤ |t| + ∑ i, |c i|) (hs.trans_le h1))
  have h3 : lin a x - s = r * K + (lin c x - t) := by
    unfold a s K
    rw [lin_add, lin_smul]
    ring
  rcases lt_or_gt_of_ne hK with h | h
  · rw [abs_of_neg h] at h2
    have h4 : lin a x - s < 0 := by linarith [(abs_lt.mp h2).2]
    rw [ite_eq_right (sub_ne_zero.mp h4.ne), Real.sign_of_neg h4, Real.sign_of_neg h]
  · rw [abs_of_pos h] at h2
    have h4 : 0 < lin a x - s := by linarith [(abs_lt.mp h2).1]
    rw [ite_eq_right (sub_ne_zero.mp h4.ne'), Real.sign_of_pos h4, Real.sign_of_pos h]

end Halfspace.Y
