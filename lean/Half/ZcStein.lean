import Half.ZcJump

/-! # The Stein estimate with the exact variation of the absolute value -/

namespace Halfspace.Z
open Real Finset X
noncomputable section
variable {n : ℕ} {k : Fin n → ℤ} {d M : ℝ} {v : Fin n → ℝ}
  {A : Finset (Fin n)} {D : Cube n → ℝ} {ψ g : ℝ → ℝ}

lemma Base.edge_F (h : Base k 0 d) (i : Fin n) (x : Cube n) :
    |df i (fun y => F (Y k y)) x - cross k i x / 2 -
      coeff k i * av i (fun y => J (Y k y)) x| ≤ 2 * coeff k i ^ 2 := by
  have he : Y k x - Y k (fl i x) = 2 * (coeff k i * sg (x i)) := diff_lin _ _ _
  have hc := h.coeff_nn i
  unfold df cross av
  cases hi : x i
  · rw [hi, show sg false = -1 by rfl] at he
    have e : Y k (fl i x) - Y k x = 2 * coeff k i := by linarith
    have hh := stein_edge hc e
    have hj : (if Y k x < 0 ∧ 0 ≤ Y k (fl i x) then (1:ℝ) else 0) =
        (if 0 ≤ Y k (fl i x) then 1 else 0) - (if 0 ≤ Y k x then 1 else 0) := by split_ifs <;> grind
    rw [hj] at hh
    rw [show sg false = -1 by rfl]
    convert hh using 2; ring
  · rw [hi, show sg true = 1 by rfl, mul_one] at he
    have hh := stein_edge hc he
    have hj : (if Y k (fl i x) < 0 ∧ 0 ≤ Y k x then (1:ℝ) else 0) =
        (if 0 ≤ Y k x then 1 else 0) - (if 0 ≤ Y k (fl i x) then 1 else 0) := by split_ifs <;> grind
    rw [hj] at hh
    rw [show sg true = 1 by rfl, one_mul, one_mul]
    exact hh

lemma Base.smooth_bound (h : Base k 0 d) (B : Cube n → ℝ) (i : Fin n) :
    |Ex (smoothErr k B i)| ≤ 3 * coeff k i ^ 2 * Ex (fun x => |B x|) := by
  rw [← Ex_av i (fun x => |B x|), ← Ex_mul_left]
  refine (abs_Ex_le _).trans (Ex_mono fun x => ?_)
  refine smooth_pair (h.coeff_nn i) (h.edge_F i x) ((J_lip _ _).trans ?_)
  change |lin (coeff k) x - lin (coeff k) (fl i x)| ≤ _
  rw [diff_lin, abs_mul, abs_mul, abs_sg, mul_one, abs_of_nonneg (h.coeff_nn i), abs_of_pos (by norm_num : (0:ℝ) < 2)]

lemma Base.grad_bound (h : Base k 0 d) (hv : dot v v ≤ 1) (hD : Mask A D)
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
  have hc := h.coeff_nn i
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


lemma Base.density_exact (h : Base k 0 d) (hv : dot v v ≤ 1) (ho : dot (kr k) v = 0)
    (hD : Mask A D) (hs : Supports ψ g) (hM : 0 ≤ M) (hm' : M ≤ 1)
    (hB : Ex (fun x => |ψ (lin v x)|) ≤ M) (hG : ∀ y, |g y| ≤ 1) :
    0.398 * |Ex (fun y => D y * ψ (lin v y)) - Jump k (fun y => D y * ψ (lin v y))| ≤
      3 * M * (z k * √(theta k)) + ((∑ i, coeff k i * variation v g i)/2 +
      ∑ i ∈ A, coeff k i) := by
  let B := fun y => D y * ψ (lin v y)
  let G := fun y => D y * g (lin v y)
  have hm (t : ℝ → ℝ) : Ex (fun x => |D x * t (lin v x)|) ≤ Ex (fun x => |t (lin v x)|) :=
    Ex_mono fun x => by rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (hD.bound x)
  have hb : Ex (fun x => |B x|) ≤ M := (hm ψ).trans hB
  have hg : Ex (fun x => |G x|) ≤ 1 :=
    (hm g).trans ((Ex_mono fun x => hG (lin v x)).trans (Ex_const _).le)
  have h₁ : ∑ i, coeff k i * |Ex (smoothErr k B i)| ≤ 3 * M * (z k * √(theta k)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h.coeff_cube (by positivity : 0 ≤ 3*M))
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    refine (mul_le_mul_of_nonneg_left ((h.smooth_bound B i).trans
      (mul_le_mul_of_nonneg_left hb (by positivity))) (h.coeff_nn i)).trans (le_of_eq (by ring))
  have h₂ := h.grad_bound hv hD hs (hb.trans hm') hg
  rw [mul_one] at h₂
  refine (mul_le_mul_of_nonneg_right a_bounds.1.le (abs_nonneg _)).trans ?_
  change X.a * |Ex B - Jump k B| ≤ _
  rw [← abs_of_pos apos, ← abs_mul, stein_sum h.pos v B G,
    show dot (coeff k) v = 0 by rw [coeff, dot_smul_left, ho, mul_zero], zero_mul, add_zero]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (add_le_add h₁ h₂))
  rw [← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [abs_mul, abs_of_nonneg (h.coeff_nn i), ← mul_add]
  exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (h.coeff_nn i)

lemma Inner.mask_sum (h : Inner k 0 d) (ha : A.card ≤ 2) :
    ∑ i ∈ A, coeff k i ≤ d + 0.0007 := by
  obtain ⟨j, hj⟩ := h.ordinary
  have hd := h.toBase.d_nn
  by_cases hj' : j ∈ A
  · rw [← add_sum_erase A _ hj']
    refine add_le_add (h.bound j) ?_
    refine (sum_le_sum fun i hi => hj i (ne_of_mem_erase hi)).trans ?_
    rw [sum_const, nsmul_eq_mul, card_erase_of_mem hj']
    have ht : ((A.card - 1 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast (by omega : A.card - 1 ≤ 1)
    linarith
  · have hi (i) (hi : i ∈ A) : coeff k i ≤ (d + 0.0007)/2 := by
      have hh : coeff k i ≤ d := h.bound i
      have hh' : coeff k i ≤ 0.0007 := hj i (by rintro rfl; contradiction)
      linarith
    refine (sum_le_sum hi).trans ?_
    rw [sum_const, nsmul_eq_mul]
    have ht : (A.card : ℝ) ≤ 2 := by exact_mod_cast ha
    nlinarith

def smoothCost (T : ℝ) := 3 * 0.00034 * T / 0.398
def gradCost (H : ℝ) := H / (2 * 0.398)
def jumpCost (T L : ℝ) := 0.00034 * L * T ^ 2
def maskCost (H : ℝ) := (H + 0.0007) / 0.398
def errOne (H T L : ℝ) := smoothCost T + maskCost H + 8 * jumpCost T L
def errLin (H T L : ℝ) := smoothCost T + maskCost H + gradCost H + 34 * jumpCost T L

structure Transfers (k : Fin n → ℤ) (e f : ℝ) : Prop where
  one : ∀ {A : Finset (Fin n)} {D : Cube n → ℝ}, Mask A D → A.card ≤ 2 →
    |E k 0 D - Ex D| ≤ e
  linTest : ∀ {A : Finset (Fin n)} {D : Cube n → ℝ}, Mask A D → A.card ≤ 2 →
    ∀ v, dot v v = 1 → dot (kr k) v = 0 →
    |E k 0 (fun x => D x * lin v x) - Ex (fun x => D x * lin v x)| ≤ f
  absTest : ∀ {A : Finset (Fin n)} {D : Cube n → ℝ}, Mask A D → A.card ≤ 2 →
    ∀ v, dot v v = 1 → dot (kr k) v = 0 →
    |E k 0 (fun x => D x * |lin v x|) - Ex (fun x => D x * |lin v x|)| ≤ f

variable {H T L : ℝ}

lemma Inner.transfer {u l V c U : ℝ} (h : Inner k 0 d) (hd : Dense k T L) (hh : d ≤ H)
    (hv : dot v v ≤ 1) (ho : dot (kr k) v = 0)
    (hD : Mask A D) (ha : A.card ≤ 2) (hs : Supports ψ g) (hM : 0 ≤ M) (hm : M ≤ 1)
    (hB : Ex (fun x => |ψ (lin v x)|) ≤ M) (hG : ∀ y, |g y| ≤ 1)
    (hV : ∑ i, variation v g i ≤ V) (hU : ∑ i ∈ A, coeff k i ≤ U)
    (ht : Test ψ u l 0) (hc : 8*u + 34*l = c) :
    |E k 0 (fun x => D x * ψ (lin v x)) - Ex (fun x => D x * ψ (lin v x))| ≤
      smoothCost T * M + gradCost H * V + U/0.398 + c * jumpCost T L := by
  have hz := zpos h.pos
  have hH := h.toBase.d_nn.trans hh
  have hT := hd.rpos
  have hL := hd.lpos
  have hc' : 0 ≤ c := by rw [← hc]; have := ht.u0; have := ht.l0; positivity
  have hj := h.toBase.jump_test hd hv hD (by omega) ht
    (show 0 ≤ c*T*L by positivity) (by rw [← hc]; simp)
  have hg := h.toBase.density_exact hv ho hD hs hM hm hB hG
  have hw : ∑ i, coeff k i * variation v g i ≤ H * V := by
    refine (sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ((h.bound i).trans hh)
      (variation_nn v g i)).trans ?_
    rw [← mul_sum]; exact mul_le_mul_of_nonneg_left hV hH
  have h₁ := mul_le_mul h.small (sqrt_le_iff.mpr ⟨hT,hd.fourth⟩) (sqrt_nonneg _) (by norm_num)
  have h₂ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 3*M by positivity)
  rw [abs_sub_comm]
  refine (abs_sub_le _ _ _).trans (add_le_add ?_ (hj.trans ?_))
  · unfold smoothCost gradCost
    linear_combination (500/199) * hg + (250/199) * hw + (500/199) * h₂ + (500/199) * hU
  · unfold jumpCost
    linarith only [mul_le_mul_of_nonneg_left h.small (show 0 ≤ c*T^2*L by positivity)]

lemma variation_abs (v : Fin n → ℝ) :
    ∑ i, variation v Real.sign i = Ex (fun x => |lin v x|) := by
  simp only [variation_eq sign_support.mono, Ex_by_parts, sign_mul_self']

lemma Inner.mean (h : Inner k 0 d) (hd : Dense k T L) (hh : d ≤ H)
    (hv : dot v v = 1) (ho : dot (kr k) v = 0) :
    (1 - smoothCost T - gradCost H) * Ex (fun x => |lin v x|) ≤
      E k 0 (fun x => |lin v x|) + 34 * jumpCost T L := by
  have hm : Ex (fun x => |lin v x|) ≤ 1 := by simpa only [hv, sqrt_one] using Ex_abs_le v
  have hD : Mask ∅ (fun _ : Cube n => 1) := ⟨fun _ _ _ => rfl, fun _ => by norm_num⟩
  have ht := h.transfer hd hh hv.le ho hD (by simp) sign_support
    (Ex_nonneg fun x => abs_nonneg _) hm (by simp) abs_sign_le (variation_abs v).le
    (show ∑ i ∈ (∅ : Finset (Fin n)), coeff k i ≤ 0 by simp)
    test_abs (show (8:ℝ)*0 + 34*1 = 34 by norm_num)
  simp only [one_mul] at ht
  linarith only [(abs_le.mp ht).1]

lemma Inner.transfers (h : Inner k 0 d) (hd : Dense k T L) (hh : d ≤ H) :
    Transfers k (errOne H T L) (errLin H T L) := by
  have hU {A : Finset (Fin n)} (ha : A.card ≤ 2) : ∑ i ∈ A, coeff k i ≤ H + 0.0007 :=
    (h.mask_sum ha).trans (by linarith)
  constructor
  · intro A D hD ha
    have hs : Supports (fun _ => 1) (fun _ => 0) := fun _ _ => by simp
    have ht := h.transfer hd hh (v := 0) (by simp) (by simp) hD ha hs zero_le_one le_rfl
      (by simp) (by simp) (show ∑ i, variation (0 : Fin n → ℝ) (fun _ => 0) i ≤ 0 by
        simp [variation]) (hU ha) test_one (show (8:ℝ)*1+34*0 = 8 by norm_num)
    simpa [errOne,maskCost] using ht
  · intro A D hD ha v hv ho
    have hs : Supports (fun y => y) (fun _ => 1) := fun _ _ => by simp
    have hm : Ex (fun x => |lin v x|) ≤ 1 := by simpa only [hv, sqrt_one] using Ex_abs_le v
    have ht := h.transfer hd hh hv.le ho hD ha hs zero_le_one le_rfl hm (by simp)
      (variation_sum hs.mono hv.le zero_le_one (by simp)) (hU ha) test_id
      (show (8:ℝ)*0+34*1 = 34 by norm_num)
    unfold errLin maskCost
    linarith only [ht]
  · intro A D hD ha v hv ho
    have hm : Ex (fun x => |lin v x|) ≤ 1 := by simpa only [hv, sqrt_one] using Ex_abs_le v
    have ht := h.transfer hd hh hv.le ho hD ha sign_support zero_le_one le_rfl
      (by simpa only [abs_abs] using hm) abs_sign_le ((variation_abs v).le.trans hm)
      (hU ha) test_abs (show (8:ℝ)*0+34*1 = 34 by norm_num)
    unfold errLin maskCost
    linarith only [ht]

end
end Halfspace.Z
