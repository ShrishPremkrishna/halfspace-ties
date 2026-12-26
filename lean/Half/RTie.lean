import Half.RWeight

/-! # One extra coordinate for ties and normalization -/

namespace Halfspace.R
open Real Finset Filter
noncomputable section
variable {n N : ℕ} {c : ℝ}

def Gain (c : ℝ) (N : ℕ) : Prop :=
  ∀ n : ℕ, n ≤ N → ∀ a : Fin n → ℝ, ∑ i, a i ^ 2 = 1 →
    (∀ x, lin a x ≠ 0) → 2 / π + c * ∑ i, a i ^ 4 ≤ W a

lemma normalize (a : Fin n → ℝ) (hf : ∀ x, lin a x ≠ 0)
    (h : ∀ b : Fin n → ℝ, ∑ i, b i ^ 2 = 1 →
      (∀ x, lin b x ≠ 0) → 2 / π + c * ∑ i, b i ^ 4 ≤ W b) :
    2 / π + c * (∑ i, a i ^ 4) / (dot a a) ^ 2 ≤ W a := by
  have ha : 0 < dot a a := (dot_self_nonneg _).lt_of_ne (by
    intro he
    have hz := (dot_self_eq_zero _).mp he.symm
    exact hf (fun _ => true) (by rw [hz, lin_zero]))
  have hr : 0 < (√(dot a a))⁻¹ := by positivity
  have hu : ∑ i, ((√(dot a a))⁻¹ • a) i ^ 2 = 1 := by
    rw [← dot_self_eq, dot_smul_left, dot_smul_right, ← mul_assoc, ← sq,
      inv_pow, sq_sqrt ha.le, inv_mul_cancel₀ ha.ne']
  have hw := h _ hu (fun x => by rw [lin_smul]; exact mul_ne_zero hr.ne' (hf x))
  rw [W_smul _ hr] at hw
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← mul_sum,
    show (√(dot a a))⁻¹ ^ 4 = ((dot a a) ^ 2)⁻¹ by
      rw [inv_pow, show 4 = 2 * 2 by decide, pow_mul, sq_sqrt ha.le]] at hw
  convert hw using 1
  ring

lemma perturb (a : Fin n → ℝ) {t : ℝ} (ht : 0 < t)
    (hd : ∀ x, lin a x ≠ 0 → t < |lin a x|) :
    (∀ x, lin (Fin.cons t a) x ≠ 0) ∧ W (Fin.cons t a) = W a + ties a ^ 2 := by
  have hp (x : Cube n) (b : Bool) :
      lin (Fin.cons t a) (Fin.cons b x) ≠ 0 ∧
      Real.sign (lin (Fin.cons t a) (Fin.cons b x)) =
        Real.sign (lin a x) + (if lin a x = 0 then 1 else (0:ℝ)) * sg b := by
    rw [lin_cons, Fin.cons_zero, Fin.tail_cons]
    by_cases hx : lin a x = 0
    · cases b <;> simp [hx, sg, ht.ne', Real.sign_of_pos ht, Real.sign_of_neg (neg_neg_of_pos ht)]
    have h := hd x hx
    rw [ite_eq_right hx, zero_mul, add_zero]
    have hb := abs_le.mp (abs_sg b).le
    rcases lt_or_gt_of_ne hx with h0 | h0
    · rw [abs_of_neg h0] at h
      have hn : t * sg b + lin a x < 0 := by nlinarith
      exact ⟨hn.ne, by rw [Real.sign_of_neg hn, Real.sign_of_neg h0]⟩
    · rw [abs_of_pos h0] at h
      have hn : 0 < t * sg b + lin a x := by nlinarith
      exact ⟨hn.ne', by rw [Real.sign_of_pos hn, Real.sign_of_pos h0]⟩
  constructor
  · intro x
    simpa using (hp (Fin.tail x) (x 0)).1
  rw [W, Fin.sum_univ_succ, add_comm (W a), ties, W]
  congr 1
  · congr 1
    rw [Ex_succ]
    refine Ex_congr fun x => ?_
    rw [(hp x true).2, (hp x false).2, Fin.cons_zero, Fin.cons_zero]
    simp only [sg, Bool.false_eq_true, ↓reduceIte]
    ring
  · refine sum_congr rfl fun i _ => ?_
    congr 1
    rw [Ex_succ]
    refine Ex_congr fun x => ?_
    rw [(hp x true).2, (hp x false).2, Fin.cons_succ, Fin.cons_succ]
    simp only [show sg true = 1 by rfl, show sg false = -1 by rfl]
    ring

lemma finite_gain (hc : 0 < c) (h : Gain c N) (hn : n + 1 ≤ N)
    (a : Fin n → ℝ) (ha : dot a a ≤ 1) :
    2 / π + c * ∑ i, a i ^ 4 ≤ W a + ties a ^ 2 := by
  let F := fun t : ℝ => 2 / π + c * (∑ i, a i ^ 4) / (1 + t ^ 2) ^ 2
  have hF : Continuous F := by unfold F; fun_prop (disch := intro x; positivity)
  have he : F 0 = 2 / π + c * ∑ i, a i ^ 4 := by simp [F]
  rw [← he]
  refine le_of_tendsto (hF.continuousWithinAt (s := Set.Ioi 0) (x := 0)).tendsto ?_
  have hsmall : ∀ᶠ t in nhdsWithin (0:ℝ) (Set.Ioi 0), ∀ x, lin a x ≠ 0 → t < |lin a x| := by
    rw [eventually_all]
    intro x
    by_cases hx : lin a x = 0
    · exact Eventually.of_forall fun _ h => absurd hx h
    filter_upwards [Ioo_mem_nhdsGT (abs_pos.mpr hx)] with t ht _ using ht.2
  filter_upwards [hsmall, self_mem_nhdsWithin] with t hd ht
  change 0 < t at ht
  obtain ⟨h1, h2⟩ := perturb a ht hd
  rw [← h2]
  refine le_trans ?_ (normalize _ h1 (h _ hn))
  rw [Fin.sum_univ_succ, dot_succ, Fin.cons_zero, Fin.tail_cons]
  simp only [Fin.cons_succ]
  have h0 := dot_self_nonneg a
  unfold F
  rw [add_comm (t * t), ← sq]
  gcongr; nlinarith [show 0 ≤ t ^ 4 by positivity]

end
end Halfspace.R
