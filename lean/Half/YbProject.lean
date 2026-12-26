import Half.YbMoments
import Half.YaNorm

/-! # Projection onto a centered pair and its orthogonal residual -/

namespace Halfspace.Y
open Real Finset
noncomputable section
variable {n q : ℕ} {a c : Fin n → ℝ} {b d : Fin q → ℝ} {L A B : ℝ}

structure PairData (c : Fin n → ℝ) (d : Fin q → ℝ) (L A B : ℝ) : Prop where
  pos : 0 < L
  center : ∑ i, c i = 0
  norm : dot c c + dot d d = L^2
  bound : L^2 ≤ 2
  vals : ∀ x y, form c d x y = 0 ∨ form c d x y = 2 ∨ form c d x y = -2
  first : L*A ≤ E (fun x y => |form c d x y|)
  residual : ∀ u : Fin n → ℝ, ∀ v : Fin q → ℝ, ∑ i, u i = 0 → dot u u + dot v v = 1 →
    dot u c + dot v d = 0 →
    B ≤ E (fun x y => Real.sign (form c d x y) * form u v x y +
      |form u v x y| * (if form c d x y = 0 then 1 else 0))

lemma PairData.zero (h : PairData c d L A B) (hn : 4 ≤ n) (he : Even n) :
    ∃ x y, form c d x y = 0 := by
  by_contra! hh
  have hz (x : Slice n) (y : Cube q) : form c d x y ^ 2 = 4 := by
    rcases h.vals x y with ht | ht | ht
    · exact (hh _ _ ht).elim
    all_goals rw [ht]; norm_num
  have ht := form_second he h.center d
  rw [E_congr hz, E_const] at ht
  have h₁ : (4:ℝ) ≤ n := by exact_mod_cast hn
  have h₂ : 0 < (n:ℝ)-1 := by linarith
  have h₃ : n * dot c c / (n-1) ≤ 1.5 * dot c c := by
    rw [div_le_iff₀ h₂]; nlinarith [dot_self_nonneg c]
  linarith [h.norm, h.bound, dot_self_nonneg d]

lemma group_zero {u : Fin n → ℝ} {v : Fin q → ℝ} (h : dot u u + dot v v = 0) : u = 0 ∧ v = 0 := by
  have := dot_self_nonneg u
  have := dot_self_nonneg v
  rw [← dot_self_eq_zero, ← dot_self_eq_zero]; constructor <;> linarith

lemma pair_decomp (h : PairData c d L A B) (hn : 4 ≤ n) (he : Even n)
    (ha : ∑ i, a i = 0) (hv : dot a a + dot b b = 1) (hf : ∀ x y, form a b x y ≠ 0) :
    ∃ (u : Fin n → ℝ) (v : Fin q → ℝ) (α τ : ℝ),
      0 < τ ∧ (∑ i, u i = 0) ∧ dot u u + dot v v = 1 ∧ dot u c + dot v d = 0 ∧
      α*L^2 = dot a c + dot b d ∧ (α*L)^2 + τ^2 = 1 ∧
      ∀ x y, form a b x y = α*form c d x y + τ*form u v x y := by
  let α := (dot a c + dot b d)/L^2
  let u := a - α • c
  let v := b - α • d
  let τ := √(dot u u + dot v v)
  have hα : α*L^2 = dot a c + dot b d := div_mul_cancel₀ _ (pow_ne_zero 2 h.pos.ne')
  have hs : ∑ i, u i = 0 := by simp [u, sum_sub_distrib, ← mul_sum, ha, h.center]
  have ho : dot u c + dot v d = 0 := by
    simp only [u, v, dot_sub_left, dot_smul_left]
    linarith [congrArg (fun x => α*x) h.norm]
  have hτ : 0 < τ := by
    apply sqrt_pos.mpr
    rcases (add_nonneg (dot_self_nonneg u) (dot_self_nonneg v)).eq_or_lt with hh | hh
    · obtain ⟨hu,hv⟩ := group_zero hh.symm
      obtain ⟨x,y,hxy⟩ := h.zero hn he
      have h₁ : a = α • c := sub_eq_zero.mp hu
      have h₂ : b = α • d := sub_eq_zero.mp hv
      exact (hf x y (by rw [h₁,h₂,form_scale,hxy,mul_zero])).elim
    exact hh
  have ht : τ^2 = dot u u + dot v v := sq_sqrt (add_nonneg (dot_self_nonneg _) (dot_self_nonneg _))
  refine ⟨τ⁻¹ • u, τ⁻¹ • v, α, τ, hτ, ?_, ?_, ?_, hα, ?_, fun x y => ?_⟩
  · simp [← mul_sum, hs]
  · simp only [dot_smul_left, dot_smul_right, ← mul_add, ← ht]
    field_simp
  · rw [dot_smul_left, dot_smul_left, ← mul_add, ho,mul_zero]
  · rw [ht]
    simp only [u, v, dot_sub_self, dot_smul_left, dot_smul_right]
    linarith [congrArg (fun x => α^2*x) h.norm, congrArg (fun x => α*x) hα]
  · rw [form_scale, ← mul_assoc, mul_inv_cancel₀ hτ.ne', one_mul]
    simp only [form, u, v, lin_sub, lin_smul]; ring

lemma pair_positive (h : PairData c d L A B) (hn : 4 ≤ n) (he : Even n)
    (ha : ∑ i, a i = 0) (hv : dot a a + dot b b = 1) (hf : ∀ x y, form a b x y ≠ 0)
    (r t : ℝ) (hr : 0 ≤ r) (ht : 0 ≤ t) (hrt : r^2+t^2 = 1)
    (hp : r*L ≤ dot a c + dot b d) :
    r*A + t*B ≤ √(weight (fun x y => Real.sign (form a b x y))) := by
  obtain ⟨u,v,α,τ,hτ,hu,hv',ho,hα,he',hform⟩ := pair_decomp h hn he ha hv hf
  have hl := h.pos
  have hl' : r ≤ α*L := le_of_mul_le_mul_right (by linarith) hl
  have hc : r/L*τ ≤ α*t := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hl]
    linarith [trial_order (hr.trans hl') ht hr he' hrt hl']
  let w := (r/L) • c + t • u
  let z := (r/L) • d + t • v
  have hw : dot w w + dot z z = 1 := by
    have hh : (r/L)^2*L^2 = r^2 := by field_simp
    simp only [w,z,dot_add_self,dot_smul_left,dot_smul_right,dot_comm c u,dot_comm d v]
    linarith [congrArg (fun x => (r/L)^2*x) h.norm, congrArg (fun x => t^2*x) hv',
      congrArg (fun x => 2*(r/L)*t*x) ho]
  have hs := weight_ge (fun x y => Real.sign (form a b x y)) w z
  rw [hw, one_mul] at hs
  refine le_trans ?_ (le_sqrt_of_sq_le hs)
  have hi (x : Slice n) (y : Cube q) :=
    pair_point ht hτ hc (form c d x y) (form u v x y) (by rw [← hform]; exact hf _ _)
  have hm := E_mono hi
  rw [E_add, E_mul_left, E_mul_left] at hm
  have hh := add_le_add (mul_le_mul_of_nonneg_left h.first (div_nonneg hr hl.le))
    (mul_le_mul_of_nonneg_left (h.residual u v hu hv' ho) ht)
  rw [show r/L*(L*A) = r*A by field_simp] at hh
  refine (hh.trans hm).trans (le_of_eq (E_congr fun x y => ?_))
  rw [hform]; congr 1
  simp only [form, w,z,lin_add,lin_smul]; ring

theorem PairData.project (h : PairData c d L A B) (hn : 4 ≤ n) (he : Even n)
    (ha : ∑ i, a i = 0) (hv : dot a a + dot b b = 1) (hf : ∀ x y, form a b x y ≠ 0)
    (r t : ℝ) (hr : 0 ≤ r) (ht : 0 ≤ t) (hrt : r^2+t^2 = 1)
    (hp : r*L ≤ |dot a c + dot b d|) :
    r*A + t*B ≤ √(weight (fun x y => Real.sign (form a b x y))) := by
  rcases abs_choice (dot a c + dot b d) with hh | hh <;> rw [hh] at hp
  · exact pair_positive h hn he ha hv hf r t hr ht hrt hp
  have h₁ : ∑ i, ((-1:ℝ) • a) i = 0 := by simp [ha]
  have h₂ : dot ((-1:ℝ) • a) ((-1:ℝ) • a) + dot ((-1:ℝ) • b) ((-1:ℝ) • b) = 1 := by
    rw [dot_smul_left,dot_smul_right,dot_smul_left,dot_smul_right]; linarith
  have h₃ := pair_positive h hn he h₁ h₂ (fun x y => by rw [form_scale]; exact mul_ne_zero (by norm_num) (hf x y))
    r t hr ht hrt (by rw [dot_smul_left,dot_smul_left]; linarith)
  simpa only [form_scale, one_mul, Real.sign_neg, weight, chiX, chiY, neg_mul, E_neg, dot,
    mul_neg, neg_neg] using h₃

end
end Halfspace.Y
