import Half.XbJump
import Half.XbTest

/-! # Two error terms in the product rule on an edge -/

namespace Halfspace.X
open Real Finset
noncomputable section

lemma mean_product {x y u v a b : ℝ} (ha : |a| ≤ u) (hb : |b| ≤ v) :
    |(a*x+b*y)/2| ≤ (u*|x|+v*|y|)/2 := by
  rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]; gcongr

lemma smooth_pair {x y α c b b' : ℝ} (hc : 0 ≤ c) (h : |α-c*((x+y)/2)| ≤ 2*c^2)
    (hl : |x-y| ≤ 2*c) :
    |α*((b+b')/2) - c*((x*b+y*b')/2)| ≤ 3*c^2*((|b|+|b'|)/2) := by
  have hd := mul_le_mul_of_nonneg_left hl hc
  rw [← abs_of_nonneg hc, ← abs_mul, abs_of_nonneg hc] at hd
  have hh := abs_le.mp hd
  have ha := abs_le.mp h
  have hx : |α-c*x| ≤ 3*c^2 := by rw [abs_le]; constructor <;> linarith
  have hy : |α-c*y| ≤ 3*c^2 := by rw [abs_le]; constructor <;> linarith
  convert mean_product (x := b) (y := b') hx hy using 1 <;> ring_nf

lemma slope_pair {x y w u v b : ℝ} (hu : |u| ≤ 1/2) (hv : |v| ≤ 1/2)
    (h : (b-w*x)*(b-w*y) ≤ 0) :
    |(u+v)/2*b - w*((u*x+v*y)/2)| ≤ |w| * (|x-y|/2) / 2 := by
  have he : |b-w*x| + |b-w*y| = |w| * |x-y| := by
    rw [← abs_mul, show w*(x-y) = (b-w*y)-(b-w*x) by ring]
    rcases mul_nonpos_iff.mp h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · rw [abs_of_nonneg h₁, abs_of_nonpos h₂, abs_of_nonpos (by linarith)]; ring
    · rw [abs_of_nonpos h₁, abs_of_nonneg h₂, abs_of_nonneg (by linarith)]; ring
  have hh := mean_product (x := b-w*x) (y := b-w*y) hu hv
  rw [show (u*(b-w*x)+v*(b-w*y))/2 = (u+v)/2*b - w*((u*x+v*y)/2) by ring] at hh
  linarith

variable {n : ℕ} {k : Fin n → ℤ} {p : Fin 2} {d : ℝ} {v : Fin n → ℝ}
  {A : Finset (Fin n)} {D : Cube n → ℝ} {ψ g : ℝ → ℝ}

def smoothErr (k : Fin n → ℤ) (B : Cube n → ℝ) (i : Fin n) (x : Cube n) : ℝ :=
  (df i (fun y => F (Y k y)) x - cross k i x / 2) * av i B x -
    coeff k i * av i (fun y => J (Y k y) * B y) x

def gradErr (k : Fin n → ℤ) (v : Fin n → ℝ) (B G : Cube n → ℝ) (i : Fin n) (x : Cube n) : ℝ :=
  av i (fun y => F (Y k y)) x * df i B x - v i * av i (fun y => F (Y k y) * G y) x

lemma smooth_bound (h : Profile k p d) (B : Cube n → ℝ) (i : Fin n) :
    |Ex (smoothErr k B i)| ≤ 3 * coeff k i ^ 2 * Ex (fun x => |B x|) := by
  rw [← Ex_av i (fun x => |B x|), ← Ex_mul_left]
  refine (abs_Ex_le _).trans (Ex_mono fun x => ?_)
  refine smooth_pair (coeff_nn h i) (edge_F h i x) ((J_lip _ _).trans ?_)
  change |lin (coeff k) x - lin (coeff k) (fl i x)| ≤ _
  rw [diff_lin, abs_mul, abs_mul, abs_sg, mul_one, abs_of_nonneg (coeff_nn h i), abs_of_pos (by norm_num : (0:ℝ) < 2)]

lemma df_abs (i : Fin n) (B : Cube n → ℝ) (x : Cube n) :
    |df i B x| = |B x - B (fl i x)| / 2 := by
  rw [df, abs_div, abs_mul, abs_sg, one_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]

lemma df_bounds (hs : Supports ψ g) (v : Fin n → ℝ) (i : Fin n) (x : Cube n) :
    (df i (fun y => ψ (lin v y)) x - v i * g (lin v x)) *
      (df i (fun y => ψ (lin v y)) x - v i * g (lin v (fl i x))) ≤ 0 := by
  have h₁ := hs (lin v x) (lin v (fl i x))
  have h₂ := hs (lin v (fl i x)) (lin v x)
  rw [diff_lin] at h₁
  rw [← neg_sub (lin v x) (lin v (fl i x)), diff_lin] at h₂
  unfold df
  rcases (show sg (x i) = 1 ∨ sg (x i) = -1 by cases x i <;> simp [sg]) with h | h <;>
    rw [h] at h₁ h₂ ⊢
  · exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  · exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)

lemma grad_off (hs : Supports ψ g) (hD : Mask A D) (v : Fin n → ℝ) (i : Fin n) (hi : i ∉ A) (x : Cube n) :
    |gradErr k v (fun y => D y * ψ (lin v y)) (fun y => D y * g (lin v y)) i x| ≤
      |v i| * |df i (fun y => g (lin v y)) x| / 2 := by
  have h := slope_pair (F_abs (Y k x)) (F_abs (Y k (fl i x))) (df_bounds hs v i x)
  rw [df_abs]
  refine le_trans ?_ h
  have he := hD.flip hi x
  simp only [gradErr, av, df, he]
  refine le_trans (le_of_eq ?_) (mul_le_of_le_one_left (abs_nonneg _) (hD.bound x))
  rw [← abs_mul]; congr 1; ring

lemma grad_on (B G : Cube n → ℝ) (hv : dot v v ≤ 1) (i : Fin n) (x : Cube n) :
    |gradErr k v B G i x| ≤ (av i (fun y => |B y|) x + av i (fun y => |G y|) x)/2 := by
  have hv' : |v i| ≤ 1 := abs_le_of_sq_le_sq ((sq_le_dot v i).trans (by simpa using hv)) (by norm_num)
  have h₁ : |av i (fun y => F (Y k y)) x| ≤ 1/2 := by
    rw [av, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith [abs_add_le (F (Y k x)) (F (Y k (fl i x))), F_abs (Y k x), F_abs (Y k (fl i x))]
  have h₂ : |df i B x| ≤ av i (fun y => |B y|) x := by rw [df_abs, av]; gcongr; exact abs_sub _ _
  have h₃ := mean_product (x := G x) (y := G (fl i x)) (F_abs (Y k x)) (F_abs (Y k (fl i x)))
  unfold gradErr
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul]
  refine (add_le_add (mul_le_mul h₁ h₂ (abs_nonneg _) (by norm_num))
    ((mul_le_of_le_one_left (abs_nonneg _) hv').trans h₃)).trans ?_
  unfold av; exact le_of_eq (by ring)

end
end Halfspace.X
