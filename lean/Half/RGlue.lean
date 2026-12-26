import Half.RReplace
import Half.RTie

/-! # The common finite comparison for a head and remainder -/

namespace Halfspace.R
open Real Finset
noncomputable section
variable {k n m N : ℕ} {r c σ : ℝ}

def blocks (h : Fin k → ℝ) (v : Fin n → ℝ) := Y.blockWeight fun x y =>
  Real.sign (lin h x + lin v y)

lemma sum_split (e : Fin k ⊕ Fin n ≃ Fin m) (a : Fin m → ℝ) (p : ℕ) :
    ∑ i, a i ^ p = (∑ i, a (e (.inl i)) ^ p) + ∑ i, a (e (.inr i)) ^ p := by
  rw [← Equiv.sum_comp e, Fintype.sum_sum_type]

lemma finite_blocks (hc : 0 < c) (hg : Gain c N) (hn : k + n + 1 ≤ N)
    (h : Fin k → ℝ) (v : Fin n → ℝ) (hu : dot h h + dot v v = 1) :
    2 / π + c * ∑ i, h i ^ 4 ≤ blocks h v +
      (Ex fun x => Ex fun y => if lin h x + lin v y = 0 then 1 else (0:ℝ)) ^ 2 := by
  let e : Fin k ⊕ Fin n ≃ Fin (k+n) := finSumFinEquiv
  let a := fun i => Sum.elim h v (e.symm i)
  have hd : dot a a = 1 := by
    rw [dot_self_eq, sum_split e]
    simp only [a, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr]
    rwa [← dot_self_eq, ← dot_self_eq]
  have h1 := finite_gain hc hg hn a hd.le
  rw [sum_split e, Y.W_join e, ties, Y.Ex_join e] at h1
  simp only [Y.lin_join, a, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr] at h1
  refine le_trans ?_ h1
  gcongr
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ => by positivity)

lemma scale_sign (h : Fin k → ℝ) (a : Fin n → ℝ) (hs : 0 < σ) (x : Cube k) (y : Cube n) :
    lin h x + lin (σ • a) y = σ * (lin a y + lin h x / σ) := by
  rw [lin_smul]
  field_simp
  ring

lemma scale_blocks (h : Fin k → ℝ) (a : Fin n → ℝ) (hs : 0 < σ) :
    blocks h (σ • a) = Y.blockWeight (fun x => resp a (lin h x / σ)) := by
  simp only [blocks, scale_sign h a hs, sign_smul hs]
  rfl

lemma regular_gain (hc : 0 < c) (hg : Gain c N) (hn : k + m + 1 ≤ N)
    (hr : 1 ≤ r) (hm : (m : ℝ) = r ^ 8) (h : Fin k → ℝ) (a : Fin n → ℝ)
    (ha : Regular a r) (hs : 0 < σ) (hu : dot h h + σ ^ 2 = 1) :
    2 / π + c * ∑ i, h i ^ 4 ≤ blocks h (σ • a) + 82 / r := by
  have hr0 : 0 < r := by linarith
  let b := fun _ : Fin m => 1 / r ^ 4
  have hb : Regular b r := by
    constructor
    · simp only [dot_self_eq, b, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hm]
      field_simp
    · intro i; unfold b; rw [abs_of_pos (by positivity : 0 < 1 / r ^ 4)]
  have hd : dot h h + dot (σ • b) (σ • b) = 1 := by
    rw [dot_smul_left, dot_smul_right, hb.unit, mul_one, ← sq, hu]
  refine (finite_blocks hc hg hn h (σ • b) hd).trans ?_
  rw [scale_blocks _ _ hs, scale_blocks _ _ hs]
  simp only [scale_sign h b hs, mul_eq_zero, hs.ne', false_or]
  exact compare_blocks (fun x => lin h x / σ) hr a ha (1 / r ^ 4) hb

lemma zero_gain (hg : Gain c N) (hn : k + 1 ≤ N)
    (h : Fin k → ℝ) (v : Fin n → ℝ) (hu : dot h h + dot v v = 1)
    (hz : dot v v = 0) (hf : ∀ x y, lin h x + lin v y ≠ 0) :
    2 / π + c * ∑ i, h i ^ 4 ≤ blocks h v := by
  have he := (dot_self_eq_zero v).mp hz
  subst v
  have hh : ∀ x, lin h x ≠ 0 := fun x => by simpa using hf x (fun _ => true)
  have hd : dot h h = 1 := by simpa using hu
  have hw := hg k (by omega) h ((dot_self_eq _).symm.trans hd) hh
  simp only [blocks, lin_zero, add_zero, split_weight, mass_eq, avg, Ex_const]
  exact hw.trans (le_add_of_nonneg_right (dot_self_nonneg _))

lemma glue (hc : 0 < c) (hg : Gain c N) (hn : k + m + 1 ≤ N)
    (hr : 1 ≤ r) (hm : (m : ℝ) = r ^ 8) (h : Fin k → ℝ) (v : Fin n → ℝ)
    (hu : dot h h + dot v v = 1) (hf : ∀ x y, lin h x + lin v y ≠ 0)
    (hd : (∀ i, r ^ 8 * v i ^ 2 ≤ dot v v) ∨
      (r ^ 2 * Ex (fun x => Ex fun y =>
        if |lin h x + lin v y| ≤ 4 * r * √(dot v v) then 1 else (0:ℝ)) ≤ 1)) :
    2 / π + c * ∑ i, h i ^ 4 ≤ blocks h v + 82 / r := by
  have hr0 : 0 < r := by linarith
  rcases (dot_self_nonneg v).eq_or_lt with hz | hz
  · exact (zero_gain hg (by omega) h v hu hz.symm hf).trans (le_add_of_nonneg_right (by positivity))
  let t := √(dot v v)
  have ht : 0 < t := sqrt_pos.mpr hz
  have ht2 : t ^ 2 = dot v v := sq_sqrt hz.le
  rcases hd with hd | hd
  · let a := t⁻¹ • v
    have he : t • a = v := smul_inv_smul₀ ht.ne' _
    have ha : Regular a r := by
      constructor
      · unfold a
        rw [dot_smul_left, dot_smul_right, ← mul_assoc, ← sq, inv_pow, ht2, inv_mul_cancel₀ hz.ne']
      · intro i
        apply abs_le_of_sq_le_sq _ (by positivity)
        simp only [a, Pi.smul_apply, smul_eq_mul, mul_pow, inv_pow, ht2, div_pow, one_pow, ← pow_mul]
        rw [inv_mul_eq_div, div_le_div_iff₀ hz (by positivity), one_mul, mul_comm]
        exact hd i
    rw [← he]
    exact regular_gain hc hg hn hr hm h a ha ht (by rw [ht2, hu])
  · refine (finite_gain hc hg (by omega) h (by linarith)).trans ?_
    exact (drop_weight h v r t hr ht ht2.symm hf hd).trans (add_le_add_right (by gcongr; norm_num) _)

end
end Halfspace.R
