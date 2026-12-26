import Half.XbDensity

/-! # Transfer of the truncated hinge sum and of masked linear tests -/

namespace Halfspace.X
open Real Finset
noncomputable section
variable {n : ℕ} {k : Fin n → ℤ} {p : Fin 2} {d s : ℝ} {v w : Fin n → ℝ}
  {A : Finset (Fin n)} {D : Cube n → ℝ} {ψ g : ℝ → ℝ}

lemma total_density (h : Early k p d w) (hv : dot v v ≤ 1) (ho : |dot (kr k) v| ≤ 4)
    (hs : 0 < s) (hs' : s ≤ 3.2) (hc : ∀ i, s*|v i| ≤ 1/2) :
    |Ex (fun x => rescale s (total p) (lin v x)) - Jump k (fun x => rescale s (total p) (lin v x))| ≤
      1.26*d + 100*z k + 10/10^9 := by
  let g := fun y => grad p (s*y)
  let ψ := rescale s (total p)
  have hg : Supports ψ g := rescale_support (total_support p) hs
  have hm : Ex (fun x => |lin v x|) ≤ 1 := (Ex_abs_le v).trans (sqrt_le_iff.mpr ⟨by norm_num, by simpa⟩)
  have hB : Ex (fun x => |ψ (lin v x)|) ≤ 4.2 := by
    refine (Ex_mono fun x => (rescale_total hs hs' p).growth (lin v x)).trans ?_
    simp only [zero_add, one_mul, Ex_add, Ex_mul_left, Ex_sq]; linarith
  have hG : Ex (fun x => g (lin v x)^2) ≤ 4.2^2 := by
    have he (x : Cube n) : g (lin v x)^2 ≤ 1 + 6.4*|lin v x| + 10.24*lin v x^2 := by
      have hh : |g (lin v x)| ≤ 1+3.2*|lin v x| := by
        refine (grad_abs p _).trans ?_
        rw [abs_mul, abs_of_pos hs]; gcongr
      have := pow_le_pow_left₀ (abs_nonneg _) hh 2
      rw [sq_abs] at this; nlinarith [sq_abs (lin v x)]
    refine (Ex_mono he).trans ?_
    rw [Ex_add, Ex_add, Ex_mul_left, Ex_mul_left, Ex_const, Ex_sq]; linarith
  have hD : Mask ∅ (fun _ : Cube n => 1) := ⟨fun _ _ _ => rfl, fun _ => by norm_num⟩
  have hh := density h.toProfile hv ho hD hg (by norm_num) hB hG
  simp only [one_mul, sum_empty, zero_mul, add_zero] at hh
  obtain ⟨j,hj⟩ := h.ordinary
  have hj' : variation v g j ≤ 1 := by
    have h₁ : |v j| ≤ 1 := abs_le_of_sq_le_sq ((sq_le_dot _ _).trans (by simpa)) (by norm_num)
    have h₂ (x : Cube n) : |df j (fun y => g (lin v y)) x| ≤ 1 := by
      rw [df_abs]
      have he : |s*lin v x - s*lin v (fl j x)| ≤ 1 := by
        rw [← mul_sub, diff_lin, abs_mul, abs_of_pos hs, abs_mul, abs_mul, abs_sg, mul_one,
          abs_of_pos (by norm_num : (0:ℝ) < 2)]
        linarith [hc j]
      exact (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr (by simpa [g] using grad_jump p he)
    unfold variation
    exact (mul_le_mul h₁ ((Ex_mono h₂).trans (Ex_const _).le) (Ex_nonneg fun x => abs_nonneg _) zero_le_one).trans (by norm_num)
  have h₁ := weighted_small h.toProfile (variation_nn v g) (variation_sum hg.mono hv (by norm_num) hG) j hj'
    (show (0:ℝ) ≤ 1.51/10^9 by norm_num) hj
  have hd := d_nonneg h.toProfile
  have hz := zpos h.pos
  have ht : √(theta k) ≤ 2 := sqrt_le_iff.mpr ⟨by norm_num, by linarith [h.flat]⟩
  apply le_of_mul_le_mul_left _ apos
  refine hh.trans ?_
  linarith [mul_le_mul_of_nonneg_left ht hz.le, mul_le_mul_of_nonneg_right a_bounds.1.le
    (show 0 ≤ 1.26*d + 100*z k + 10/10^9 by positivity)]

structure Narrow (k : Fin n → ℤ) (p : Fin 2) (d : ℝ) : Prop extends Profile k p d where
  tiny : z k ≤ 1.02/10^9
  flat : theta k ≤ 1.04
  many : 0.98 * N k ≤ (ones k).card
  max : d ≤ 0.0000083
  ordinary : ∃ j, ∀ i, i ≠ j → coeff k i ≤ 3/10^9

lemma Narrow.dense (h : Narrow k p d) : Dense k 1.025 1.02 :=
  dense_narrow h.pos h.small h.flat h.many

lemma simple_density (h : Narrow k p d) (hv : dot v v ≤ 1) (ho : |dot (kr k) v| ≤ 4)
    (hD : Mask A D) (ha : A.card ≤ 44) (hs : Supports ψ g)
    (hB : Ex (fun x => |ψ (lin v x)|) ≤ 1) (hg : ∀ y, |g y| ≤ 1) :
    |Ex (fun x => D x * ψ (lin v x)) - Jump k (fun x => D x * ψ (lin v x))| ≤
      4*d + 100*z k + 400/10^9 := by
  have hG : Ex (fun x => g (lin v x)^2) ≤ 1^2 := by
    rw [← Ex_const (n := n) (1^2 : ℝ)]
    exact Ex_mono fun x => by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hg _) _
  have hh := density h.toProfile hv ho hD hs zero_le_one hB hG
  obtain ⟨j,hj⟩ := h.ordinary
  have hm : ∑ i ∈ A, coeff k i ≤ d + 3/10^9*44 := by
    have ht : ∑ i, (if i ∈ A then (1:ℝ) else 0) ≤ 44 := by simp; exact_mod_cast ha
    simpa using weighted_small h.toProfile (w := fun i => if i ∈ A then 1 else 0)
      (fun i => by split <;> norm_num) ht j (by split <;> norm_num) (by norm_num : (0:ℝ) ≤ 3/10^9) hj
  have hd := d_nonneg h.toProfile
  have hz := zpos h.pos
  have h₁ : ∑ i, coeff k i * variation v g i ≤ d := by
    refine (sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (h.bound i) (variation_nn v g i)).trans ?_
    rw [← mul_sum]
    exact mul_le_of_le_one_right hd (variation_sum hs.mono hv zero_le_one hG)
  have ht : √(theta k) ≤ 2 := sqrt_le_iff.mpr ⟨by norm_num, by linarith [h.flat]⟩
  apply le_of_mul_le_mul_left _ apos
  refine hh.trans ?_
  linarith [mul_le_mul_of_nonneg_left ht hz.le, mul_le_mul_of_nonneg_right a_bounds.1.le
    (show 0 ≤ 4*d + 100*z k + 400/10^9 by positivity)]

lemma jump_test {u l q C R L : ℝ} (h : Profile k p d) (hd : Dense k R L) (hv : dot v v ≤ 1)
    (hD : Mask A D) (ha : A.card ≤ 44) (ht : Test ψ u l q)
    (hc : 0 ≤ C) (hc' : (8*u+34*l+154*q)*R*L ≤ C) :
    |Jump k (fun x => D x * ψ (lin v x)) - E k p.val (fun x => D x * ψ (lin v x))| ≤ 2*C*(z k * R) := by
  have hs (i : Fin n) (b : Bool) : Step k (bit i b (fun x => D x * ψ (lin v x))) C := by
    have he : bit i b (fun x => D x * ψ (lin v x)) = fun x => bit i b D x * ψ (lin v x) := by
      funext x; simp only [bit]; split <;> simp
    rw [he]
    exact hd.step (hD.bit_mask i b) ((card_insert_le _ _).trans (by omega)) hv ht hc'
  refine (jump_move h hc hs).trans ?_
  have hz := zpos h.pos
  have hh := sqrt_le_iff.mpr ⟨hd.rpos,hd.fourth⟩
  gcongr

lemma total_transfer {R L C : ℝ} (h : Early k p d w) (hd : Dense k R L) (hv : dot v v ≤ 1)
    (ho : |dot (kr k) v| ≤ 4) (hs : 0 < s) (hs' : s ≤ 3.2) (hc : ∀ i, s*|v i| ≤ 1/2)
    (hC : 0 ≤ C) (hC' : (8*0+34*1+154*3.2)*R*L ≤ C) :
    |Ex (fun x => rescale s (total p) (lin v x)) - E k p.val (fun x => rescale s (total p) (lin v x))| ≤
      1.26*d + 100*z k + 10/10^9 + 2*C*(z k * R) := by
  have hD : Mask ∅ (fun _ : Cube n => 1) := ⟨fun _ _ _ => rfl, fun _ => by norm_num⟩
  have hj := jump_test h.toProfile hd hv hD (by simp) (rescale_total hs hs' p) hC hC'
  simp only [one_mul] at hj
  exact (abs_sub_le _ _ _).trans (add_le_add (total_density h hv ho hs hs' hc) hj)

lemma simple_step {u l : ℝ} (h : Narrow k p d) (hv : dot v v ≤ 1)
    (hD : Mask A D) (ha : A.card ≤ 44) (ht : Test ψ u l 0)
    (hc : (8*u+34*l)*1.025*1.02 ≤ 40) :
    Step k (fun x => D x * ψ (lin v x)) 40 :=
  h.dense.step hD (by omega) hv ht (by simpa using hc)

lemma simple_transfer {u l : ℝ} (h : Narrow k p d) (hv : dot v v ≤ 1) (ho : |dot (kr k) v| ≤ 4)
    (hD : Mask A D) (ha : A.card ≤ 44) (hs : Supports ψ g)
    (hB : Ex (fun x => |ψ (lin v x)|) ≤ 1) (hg : ∀ y, |g y| ≤ 1)
    (ht : Test ψ u l 0) (hc : (8*u+34*l)*1.025*1.02 ≤ 40) :
    |E k p.val (fun x => D x * ψ (lin v x)) - Ex (fun x => D x * ψ (lin v x))| ≤ 0.000035 := by
  have hj := jump_test h.toProfile h.dense hv hD ha ht (show (0:ℝ) ≤ 40 by norm_num) (by simpa using hc)
  rw [abs_sub_comm]
  refine (abs_sub_le _ _ _).trans ((add_le_add (simple_density h hv ho hD ha hs hB hg) hj).trans ?_)
  linarith [h.tiny, h.max]

lemma test_one : Test (fun _ => 1) 1 0 0 := by
  exact ⟨zero_le_one, le_rfl, le_rfl, fun _ => by simp, fun _ _ => by simp⟩

lemma test_id : Test (fun y => y) 0 1 0 := by
  exact ⟨le_rfl, zero_le_one, le_rfl, fun _ => by simp, fun _ _ => by simp⟩

lemma test_abs : Test (fun y => |y|) 0 1 0 := by
  exact ⟨le_rfl, zero_le_one, le_rfl, fun _ => by simp, fun x y => by simpa using abs_abs_sub_abs_le_abs_sub x y⟩

lemma transfer_one (h : Narrow k p d) (hD : Mask A D) (ha : A.card ≤ 44) :
    |E k p.val D - Ex D| ≤ 0.000035 := by
  have hs : Supports (fun _ => 1) (fun _ => 0) := fun _ _ => by simp
  simpa using simple_transfer (v := 0) h (by simp) (by norm_num) hD ha hs (by simp) (by simp) test_one (by norm_num)

lemma transfer_id (h : Narrow k p d) (hv : dot v v ≤ 1) (ho : |dot (kr k) v| ≤ 4)
    (hD : Mask A D) (ha : A.card ≤ 44) :
    |E k p.val (fun x => D x * lin v x) - Ex (fun x => D x * lin v x)| ≤ 0.000035 := by
  have hs : Supports (fun y => y) (fun _ => 1) := fun _ _ => by simp
  exact simple_transfer (ψ := fun y => y) h hv ho hD ha hs ((Ex_abs_le v).trans (sqrt_le_iff.mpr ⟨by norm_num, by simpa⟩))
    (by simp) test_id (by norm_num)

lemma transfer_abs (h : Narrow k p d) (hv : dot v v ≤ 1) (ho : |dot (kr k) v| ≤ 4)
    (hD : Mask A D) (ha : A.card ≤ 44) :
    |E k p.val (fun x => D x * |lin v x|) - Ex (fun x => D x * |lin v x|)| ≤ 0.000035 := by
  exact simple_transfer h hv ho hD ha sign_support (by
    simp only [abs_abs]; exact (Ex_abs_le v).trans (sqrt_le_iff.mpr ⟨by norm_num, by simpa⟩))
    abs_sign_le test_abs (by norm_num)

end
end Halfspace.X
