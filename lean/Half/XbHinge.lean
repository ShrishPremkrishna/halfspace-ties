import Half.XbTail

/-! # Hinge transfer at an early resonance -/

namespace Halfspace.X
open Real Finset
noncomputable section
variable {n : ℕ} {k : Fin n → ℤ} {p : Fin 2} {d s : ℝ} {v w : Fin n → ℝ}

lemma hinge_move {R L C : ℝ} (h : Profile k p d) (hd : Dense k R L) (hv : dot v v ≤ 1)
    (hs : 0 < s) (hC : 0 ≤ C) (hC' : (8*0+34*2+154*0)*R*L ≤ C) :
    E k p.val (fun x => rescale s (total p) (lin v x)) ≤
      (∑ j ∈ grid p, E k j (fun x => rescale s (hinge j) (lin v x))) + 132*(C*z k) := by
  have hD : Mask ∅ (fun _ : Cube n => 1) := ⟨fun _ _ _ => rfl, fun _ => by norm_num⟩
  have he (j : ℤ) (_ : j ∈ grid p) : Step k (fun x => rescale s (hinge j) (lin v x)) C := by
    simpa only [one_mul] using hd.step hD (by simp) hv (rescale_test hs j) hC'
  have hh := (abs_le.mp (grid_move h _ hC he)).1
  simp only [rescale, total, sum_div] at hh ⊢
  linarith

lemma hinge_bound {R L C K : ℝ} (h : Early k p d w) (hd : Dense k R L) (hv : dot v v ≤ 1)
    (ho : |dot (kr k) v| ≤ 4) (hs : 0 < s) (hs' : s ≤ 3.2) (hc : ∀ i, s*|v i| ≤ 1/2)
    (hw : w = s • v) (hC : 0 ≤ C) (hC' : (8*0+34*2+154*0)*R*L ≤ C)
    (hK : 0 ≤ K) (hK' : (8*0+34*1+154*3.2)*R*L ≤ K)
    (he : 100*z k + 10/10^9 + 2*K*(z k*R) + 132*(C*z k) + 1/10^7 ≤ eps k) :
    Ex (fun x => H p (lin w x)) - s*(1.26*d + eps k) ≤
      ∑ j ∈ grid p, E k j (fun x => hinge j (lin w x)) := by
  have h₁ := (abs_le.mp (total_transfer h hd hv ho hs hs' hc hK hK')).2
  have h₂ := hinge_move h.toProfile hd hv hs hC hC'
  have h₃ := tail_mean hv hs hs' p
  have hh : Ex (fun x => rescale s (total p) (lin v x)) + 1/10^7 ≤
      (∑ j ∈ grid p, E k j (fun x => rescale s (hinge j) (lin v x))) + (1.26*d + eps k) := by
    linarith
  have h₄ := h₃.trans (mul_le_mul_of_nonneg_left hh hs.le)
  rw [mul_add, mul_sum] at h₄
  simp only [← E_mul, rescale, mul_div_cancel₀ _ hs.ne'] at h₄
  simp only [hw, lin_smul]
  linarith

theorem early_hinge (h : Early k p d w) : Hinge k p d w := by
  by_cases hw : w = 0
  · unfold Hinge
    have hz : H p 0 = 0 := by
      fin_cases p <;> norm_num [H, sd, round]
    simp [hw, hz]
  have hs := hat_pos hw
  have hv := hat_self hw
  have he : w = √(dot w w) • hat w := by unfold hat; rw [smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
  have ho : |dot (kr k) (hat w)| ≤ 4 := by
    rw [dot_comm, hat_dot, dot_comm w (kr k), h.orth, ← sq_sqrt (dot_self_nonneg w)]
    rw [mul_neg, inv_mul_eq_div, sqrt_sq hs.le, sq, mul_div_cancel_right₀ _ hs.ne', abs_neg, abs_of_pos hs]
    linarith [h.size]
  have hc (i : Fin n) : √(dot w w) * |hat w i| ≤ 1/2 := by
    have h₁ := congrFun he i
    rw [Pi.smul_apply, smul_eq_mul] at h₁
    rw [← abs_of_pos hs, ← abs_mul, ← h₁]; exact h.rounded i
  unfold Hinge
  refine le_trans ?_ (sum_hinge_le h.toProfile w)
  have ht := h.tiny
  by_cases hf : theta k ≤ 1.04
  · have hd := dense_narrow h.pos h.small hf (many_ones h.toProfile hf)
    exact hinge_bound h hd hv.le ho hs h.size hc he (show (0:ℝ) ≤ 72 by norm_num) (by norm_num)
      (show (0:ℝ) ≤ 552 by norm_num) (by norm_num) (by rw [eps, ite_eq_left hf]; linarith)
  · have hd := dense_general h.pos h.small h.flat h.many
    exact hinge_bound h hd hv.le ho hs h.size hc he (show (0:ℝ) ≤ 340 by norm_num) (by norm_num)
      (show (0:ℝ) ≤ 2640 by norm_num) (by norm_num) (by rw [eps, ite_eq_right hf]; linarith)

end
end Halfspace.X
