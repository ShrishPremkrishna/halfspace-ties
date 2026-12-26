import Half.XbProduct

/-! # Summing the discrete Stein identity -/

namespace Halfspace.X
open Real Finset
noncomputable section
variable {n : ℕ} {k : Fin n → ℤ} {p : Fin 2} {d M : ℝ} {v : Fin n → ℝ}
  {A : Finset (Fin n)} {D : Cube n → ℝ} {ψ g : ℝ → ℝ}

lemma product_mean (k : Fin n → ℤ) (v : Fin n → ℝ) (B G : Cube n → ℝ) (i : Fin n) :
    Ex (smoothErr k B i) + Ex (gradErr k v B G i) =
      Ex (df i (fun x => F (Y k x) * B x)) - Ex (fun x => cross k i x * B x) / 2 -
      coeff k i * Ex (fun x => J (Y k x) * B x) - v i * Ex (fun x => F (Y k x) * G x) := by
  rw [← cross_av i B, ← Ex_av i (fun x => J (Y k x) * B x), ← Ex_av i (fun x => F (Y k x) * G x),
    ← Ex_add, ← Ex_div, ← Ex_mul_left, ← Ex_mul_left, ← Ex_sub, ← Ex_sub, ← Ex_sub]
  refine Ex_congr fun x => ?_
  simp only [smoothErr, gradErr, df, av]
  ring

lemma stein_sum (hn : 0 < N k) (v : Fin n → ℝ) (B G : Cube n → ℝ) :
    a * (Ex B - Jump k B) =
      ∑ i, coeff k i * (Ex (smoothErr k B i) + Ex (gradErr k v B G i)) +
      dot (coeff k) v * Ex (fun x => F (Y k x) * G x) := by
  have hJ : Ex (fun x => J (Y k x) * B x) =
      Ex (fun x => F (Y k x)*B x*lin (coeff k) x) - a * Ex B := by
    rw [← Ex_mul_left, ← Ex_sub]
    exact Ex_congr fun x => by unfold Y J; ring
  have h₁ (i : Fin n) : coeff k i * (Ex (smoothErr k B i) + Ex (gradErr k v B G i)) =
      coeff k i * Ex (df i (fun x => F (Y k x)*B x)) - coeff k i * Ex (fun x => cross k i x * B x) / 2 -
      coeff k i ^ 2 * Ex (fun x => J (Y k x) * B x) - coeff k i * v i * Ex (fun x => F (Y k x) * G x) := by
    rw [product_mean]; ring
  rw [sum_congr rfl (fun i _ => h₁ i), sum_sub_distrib, sum_sub_distrib, sum_sub_distrib, ← sum_div,
    ← sum_mul, ← sum_mul, Ex_by_parts, coeff_sq hn, hJ, dot, Jump, a]
  have hk := k0_pos
  field_simp; ring

def variation (v : Fin n → ℝ) (g : ℝ → ℝ) (i : Fin n) : ℝ :=
  |v i| * Ex (fun x => |df i (fun y => g (lin v y)) x|)

lemma variation_nn (v : Fin n → ℝ) (g : ℝ → ℝ) (i : Fin n) : 0 ≤ variation v g i :=
  mul_nonneg (abs_nonneg _) (Ex_nonneg fun _ => abs_nonneg _)

lemma variation_eq (hg : Monotone g) (v : Fin n → ℝ) (i : Fin n) :
    variation v g i = v i * Ex (df i (fun y => g (lin v y))) := by
  rw [variation, ← Ex_mul_left, ← Ex_mul_left]
  refine Ex_congr fun x => ?_
  rw [← abs_mul, abs_of_nonneg]
  have h : 0 ≤ (lin v x - lin v (fl i x)) * (g (lin v x) - g (lin v (fl i x))) := by
    rcases le_total (lin v x) (lin v (fl i x)) with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h) (sub_nonpos.mpr (hg h))
    · exact mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (hg h))
  rw [diff_lin] at h
  simp only [df]; linarith

lemma variation_sum (hg : Monotone g) (hv : dot v v ≤ 1) (hM : 0 ≤ M)
    (he : Ex (fun x => g (lin v x)^2) ≤ M^2) : ∑ i, variation v g i ≤ M := by
  simp only [variation_eq hg, Ex_by_parts]
  apply (abs_le_of_sq_le_sq' _ hM).2
  refine (Ex_cs _ _).trans ?_
  rw [Ex_sq]
  exact (mul_le_of_le_one_right (Ex_nonneg fun _ => sq_nonneg _) hv).trans he

lemma grad_bound (h : Profile k p d) (hv : dot v v ≤ 1) (hD : Mask A D)
    (hs : Supports ψ g)
    (hB : Ex (fun x => |D x * ψ (lin v x)|) ≤ M)
    (hG : Ex (fun x => |D x * g (lin v x)|) ≤ M) :
    ∑ i, coeff k i * |Ex (gradErr k v (fun y => D y * ψ (lin v y)) (fun y => D y * g (lin v y)) i)| ≤
      (∑ i, coeff k i * variation v g i)/2 + (∑ i ∈ A, coeff k i) * M := by
  let B := fun y => D y * ψ (lin v y)
  let G := fun y => D y * g (lin v y)
  have he : ∑ i ∈ A, coeff k i = ∑ i, (if i ∈ A then coeff k i else 0) := by simp
  rw [he, sum_div, sum_mul, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have hc := coeff_nn h i
  by_cases hi : i ∈ A
  · rw [ite_eq_left hi]
    have hi' : |Ex (gradErr k v B G i)| ≤ M := by
      refine (abs_Ex_le _).trans ((Ex_mono (grad_on B G hv i)).trans ?_)
      rw [Ex_div, Ex_add, Ex_av, Ex_av]
      exact (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr ((add_le_add hB hG).trans (le_of_eq (by ring)))
    exact (mul_le_mul_of_nonneg_left hi' hc).trans (le_add_of_nonneg_left
      (div_nonneg (mul_nonneg hc (variation_nn _ _ _)) (by norm_num)))
  · rw [ite_eq_right hi, zero_mul, add_zero, mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ((abs_Ex_le _).trans ((Ex_mono (grad_off hs hD v i hi)).trans ?_)) hc
    rw [Ex_div, Ex_mul_left]; exact le_rfl

lemma density (h : Profile k p d) (hv : dot v v ≤ 1) (ho : |dot (kr k) v| ≤ 4)
    (hD : Mask A D) (hs : Supports ψ g) (hM : 0 ≤ M)
    (hB : Ex (fun x => |ψ (lin v x)|) ≤ M)
    (hG : Ex (fun x => g (lin v x)^2) ≤ M^2) :
    a * |Ex (fun y => D y * ψ (lin v y)) - Jump k (fun y => D y * ψ (lin v y))| ≤
      3 * M * (z k * √(theta k)) + ((∑ i, coeff k i * variation v g i)/2 +
      (∑ i ∈ A, coeff k i) * M) + 2 * z k * M := by
  let B := fun y => D y * ψ (lin v y)
  let G := fun y => D y * g (lin v y)
  have hm (t : ℝ → ℝ) : Ex (fun x => |D x * t (lin v x)|) ≤ Ex (fun x => |t (lin v x)|) :=
    Ex_mono fun x => by rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (hD.bound x)
  have hb : Ex (fun x => |B x|) ≤ M := (hm ψ).trans hB
  have hg : Ex (fun x => |G x|) ≤ M := by
    refine (hm g).trans ((abs_le_of_sq_le_sq' ?_ hM).2)
    have hh := Ex_cs (fun x => |g (lin v x)|) (fun _ => 1)
    simp only [mul_one, sq_abs, one_pow, Ex_const] at hh
    exact hh.trans hG
  have h₁ : ∑ i, coeff k i * |Ex (smoothErr k B i)| ≤ 3 * M * (z k * √(theta k)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (coeff_cube h) (by positivity : 0 ≤ 3*M))
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    refine (mul_le_mul_of_nonneg_left ((smooth_bound h B i).trans
      (mul_le_mul_of_nonneg_left hb (by positivity))) (coeff_nn h i)).trans (le_of_eq (by ring))
  have h₂ := grad_bound h hv hD hs hb hg
  have h₃ : |dot (coeff k) v * Ex (fun x => F (Y k x) * G x)| ≤ 2 * z k * M := by
    have hz := zpos h.pos
    have hh : |Ex (fun x => F (Y k x) * G x)| ≤ 1/2 * M := by
      refine (abs_Ex_le _).trans (le_trans ?_ (mul_le_mul_of_nonneg_left hg (by norm_num : (0:ℝ) ≤ 1/2)))
      rw [← Ex_mul_left]
      exact Ex_mono fun x => by rw [abs_mul]; exact mul_le_mul_of_nonneg_right (F_abs _) (abs_nonneg _)
    rw [abs_mul, coeff, dot_smul_left, abs_mul, abs_of_pos hz]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left ho hz.le) hh (abs_nonneg _) (by positivity)).trans
      (le_of_eq (by ring))
  change a * |Ex B - Jump k B| ≤ _
  rw [← abs_of_pos apos, ← abs_mul, stein_sum h.pos v B G]
  refine (abs_add_le _ _).trans (add_le_add ((abs_sum_le_sum_abs _ _).trans ?_) h₃)
  refine le_trans ?_ (add_le_add h₁ h₂)
  rw [← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [abs_mul, abs_of_nonneg (coeff_nn h i), ← mul_add]
  exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (coeff_nn h i)

lemma weighted_small (h : Profile k p d) {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hs : ∑ i, w i ≤ M) (j : Fin n) (hj : w j ≤ 1) {r : ℝ} (hr : 0 ≤ r)
    (hb : ∀ i, i ≠ j → coeff k i ≤ r) :
    ∑ i, coeff k i * w i ≤ d + r*M := by
  have hd := d_nonneg h
  have hi (i : Fin n) : coeff k i * w i ≤ (if i = j then d else 0) + r * w i := by
    split_ifs with he
    · subst i
      exact (mul_le_mul (h.bound j) hj (hw j) hd).trans (by rw [mul_one]; exact le_add_of_nonneg_right (mul_nonneg hr (hw j)))
    · rw [zero_add]; exact mul_le_mul_of_nonneg_right (hb i he) (hw i)
  refine (sum_le_sum fun i _ => hi i).trans ?_
  rw [sum_add_distrib, ← mul_sum]; simp only [sum_ite_eq', mem_univ, ite_true]
  gcongr

end
end Halfspace.X
