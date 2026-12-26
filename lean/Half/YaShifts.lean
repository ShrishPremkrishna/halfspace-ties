import Half.YaCube

/-! # Shifted forms on the free cube -/

namespace Halfspace.Y
open Real Finset
noncomputable section
variable {q : ℕ} (b : Fin q → ℝ)

def shiftSign (s : ℝ) (y : Cube q) := Real.sign (s + lin b y)
def bias (s : ℝ) := Ex (shiftSign b s)
def vec (s : ℝ) (i : Fin q) := Ex fun y => shiftSign b s y * sg (y i)
def Free (s : ℝ) : Prop := ∀ y, s + lin b y ≠ 0

lemma shift_neg (s : ℝ) (y : Cube q) : shiftSign b (-s) (neg y) = -shiftSign b s y := by
  rw [shiftSign, shiftSign, lin_neg, ← neg_add, Real.sign_neg]

lemma bias_neg (s : ℝ) : bias b (-s) = -bias b s := by
  unfold bias
  rw [← Ex_equiv neg (shiftSign b (-s)), ← Ex_neg]
  exact Ex_congr (shift_neg b s)

lemma vec_neg (s : ℝ) : vec b (-s) = vec b s := by
  funext i
  unfold vec
  rw [← Ex_equiv neg]
  simp only [shift_neg, sg_neg, neg_mul_neg]

lemma bias_abs (s : ℝ) : bias b |s| ^ 2 = bias b s ^ 2 := by
  rcases abs_choice s with h | h <;> rw [h]
  rw [bias_neg, neg_sq]

lemma vec_abs (s : ℝ) : vec b |s| = vec b s := by
  rcases abs_choice s with h | h <;> rw [h]
  exact vec_neg _ _

lemma free_neg {s : ℝ} (h : Free b s) : Free b (-s) := by
  intro y
  have := h (neg y)
  rw [lin_neg] at this
  intro hh; apply this; linarith

lemma prepend_free {s : ℝ} (hs : Free b s) :
    ∀ x, lin (Fin.cons s b : Fin (q + 1) → ℝ) x ≠ 0 := by
  intro x
  have h := lin_cons (Fin.cons s b : Fin (q + 1) → ℝ) (x 0) (Fin.tail x)
  rw [Fin.cons_self_tail] at h
  rw [h]
  cases x 0
  · simpa [sg] using free_neg b hs (Fin.tail x)
  · simpa [sg] using hs (Fin.tail x)

lemma shift_weight {s : ℝ} (hs : Free b s) :
    0.74 ^ 2 ≤ bias b s ^ 2 + dot (vec b s) (vec b s) := by
  have h := cube_bound _ (prepend_free b hs)
  have e := W_cons b (-s)
  rw [neg_neg] at e
  rw [e] at h
  unfold bias shiftSign
  simp only [vec, shiftSign, dot_self_eq, sub_neg_eq_add, add_comm s] at h ⊢
  exact h

lemma two_shifts {s t : ℝ} (hs : Free b s) (ht : Free b t) :
    0.74 ^ 2 ≤ (bias b s ^ 2 + bias b t ^ 2) / 2 +
      dot (vec b s + vec b t) (vec b s + vec b t) / 4 := by
  let a : Fin (q+1) → ℝ := Fin.cons ((s - t) / 2) b
  let r := (s + t) / 2
  have h₁ (y : Cube q) : r + lin a (Fin.cons true y) = s + lin b y := by
    rw [lin_cons]; simp [a, r, sg]; ring
  have h₂ (y : Cube q) : r + lin a (Fin.cons false y) = t + lin b y := by
    rw [lin_cons]; simp [a, r, sg]; ring
  have hf : Free a r := by
    intro x
    rw [← Fin.cons_self_tail x]
    cases x 0
    · rw [h₂]; exact ht _
    · rw [h₁]; exact hs _
  have h := shift_weight a hf
  have h3 (y : Cube q) : shiftSign a r (Fin.cons true y) = shiftSign b s y := by rw [shiftSign, h₁, shiftSign]
  have h4 (y : Cube q) : shiftSign a r (Fin.cons false y) = shiftSign b t y := by rw [shiftSign, h₂, shiftSign]
  have e1 : bias a r = (bias b s + bias b t) / 2 := by
    rw [bias, Ex_succ]
    simp only [h3, h4, Ex_div, Ex_add, bias]
  have e2 : vec a r 0 = (bias b s - bias b t) / 2 := by
    rw [vec, Ex_succ]
    simp only [h3, h4, Fin.cons_zero, sg, ite_true, Bool.false_eq_true, ite_false, mul_one, mul_neg,
      Ex_div, Ex_add, Ex_neg, bias, sub_eq_add_neg]
  have e3 : Fin.tail (vec a r) = (1 / 2 : ℝ) • (vec b s + vec b t) := by
    funext i
    change vec a r i.succ = _
    rw [vec, Ex_succ]
    simp only [h3, h4, Fin.cons_succ, Ex_div, Ex_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul, vec]
    ring
  rw [e1, dot_succ, e2, e3, dot_smul_left, dot_smul_right] at h
  linarith

lemma corr_bound (f : Cube q → ℝ) :
    let w := fun i => Ex fun x => f x * sg (x i)
    dot w w ≤ Ex (fun x => f x ^ 2) := by
  intro w
  have h := Ex_cs f (lin w)
  rw [Ex_mul_lin, Ex_sq] at h
  have hn := dot_self_nonneg w
  rcases hn.eq_or_lt with h0 | h0
  · rw [← h0]
    exact Ex_nonneg fun _ => sq_nonneg _
  apply le_of_mul_le_mul_right _ h0
  exact (sq _).symm.le.trans h

def oddPart (s : ℝ) (y : Cube q) := (shiftSign b s y + shiftSign b (-s) y) / 2

lemma odd_vec (s : ℝ) (i : Fin q) : Ex (fun y => oddPart b s y * sg (y i)) = vec b s i := by
  simp only [oddPart, div_mul_eq_mul_div, add_mul, Ex_div, Ex_add]
  change (vec b s i + vec b (-s) i) / 2 = _
  rw [vec_neg]; ring

lemma sign_increasing {s t : ℝ} (h : s ≤ t) : Real.sign s ≤ Real.sign t := by
  rcases lt_trichotomy s 0 with hs | hs | hs
  · rw [Real.sign_of_neg hs]
    exact (abs_le.mp (abs_sign_le t)).1
  · subst s
    rcases h.eq_or_lt with ht | ht
    · rw [← ht]
    · rw [Real.sign_zero, Real.sign_of_pos ht]; norm_num
  · rw [Real.sign_of_pos hs, Real.sign_of_pos (hs.trans_le h)]

lemma odd_point {s t z : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    ((Real.sign (s+z) + Real.sign (-s+z)) / 2 - (Real.sign (t+z) + Real.sign (-t+z)) / 2) ^ 2 ≤
    ((Real.sign (t+z) - Real.sign (-t+z)) - (Real.sign (s+z) - Real.sign (-s+z))) / 2 := by
  rcases lt_trichotomy z 0 with h | h | h
  · rw [Real.sign_of_neg (show -t+z < 0 by linarith), Real.sign_of_neg (show -s+z < 0 by linarith)]
    have h1 := sign_increasing (show s+z ≤ t+z by linarith)
    rcases Real.sign_apply_eq (s+z) with a | a | a <;> rcases Real.sign_apply_eq (t+z) with c | c | c <;> rw [a, c] at h1 ⊢ <;> norm_num at h1 <;> norm_num
  · subst z
    simp only [add_zero, Real.sign_neg]
    have := sign_increasing hst
    linarith
  · rw [Real.sign_of_pos (show t+z > 0 by linarith), Real.sign_of_pos (show s+z > 0 by linarith)]
    have h1 := sign_increasing (show -t+z ≤ -s+z by linarith)
    rcases Real.sign_apply_eq (-s+z) with a | a | a <;> rcases Real.sign_apply_eq (-t+z) with c | c | c <;> rw [a, c] at h1 ⊢ <;> norm_num at h1 <;> norm_num

lemma vec_order {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    dot (vec b s - vec b t) (vec b s - vec b t) ≤ bias b t - bias b s := by
  have h1 := corr_bound (fun y => oddPart b s y - oddPart b t y)
  have he : (fun i => Ex fun y => (oddPart b s y - oddPart b t y) * sg (y i)) =
      vec b s - vec b t := by
    funext i
    simp only [sub_mul, Ex_sub, odd_vec, Pi.sub_apply]
  dsimp only at h1
  rw [he] at h1
  refine h1.trans ?_
  have h2 : ∀ y, (oddPart b s y - oddPart b t y) ^ 2 ≤
      ((shiftSign b t y - shiftSign b (-t) y) - (shiftSign b s y - shiftSign b (-s) y)) / 2 :=
    fun y => odd_point hs hst
  refine (Ex_mono h2).trans ?_
  rw [Ex_div, Ex_sub, Ex_sub, Ex_sub]
  change ((bias b t - bias b (-t)) - (bias b s - bias b (-s))) / 2 ≤ _
  rw [bias_neg, bias_neg]
  linarith

lemma vec_diff (s t : ℝ) :
    dot (vec b s - vec b t) (vec b s - vec b t) ≤ |bias b |s| - bias b (abs t)| := by
  rw [← vec_abs b s, ← vec_abs b t]
  rcases le_total |s| |t| with h | h
  · exact (vec_order b (abs_nonneg _) h).trans (by rw [abs_sub_comm]; exact le_abs_self _)
  · have h1 := vec_order b (abs_nonneg _) h
    rw [dot_sub_self, dot_comm (vec b |t|) (vec b |s|)] at h1
    rw [dot_sub_self]
    linarith [le_abs_self (bias b |s| - bias b |t|)]

lemma bias_positive (s : ℝ) : 0 ≤ bias b |s| := by
  have h : bias b (-|s|) ≤ bias b |s| :=
    Ex_mono fun y => sign_increasing (by linarith [abs_nonneg s])
  rw [bias_neg] at h
  linarith

end
end Halfspace.Y
