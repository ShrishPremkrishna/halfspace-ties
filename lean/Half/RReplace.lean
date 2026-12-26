import Half.RMoment

/-! # Replacing a regular remainder by equal signs -/

namespace Halfspace.R
open Real Finset
noncomputable section
variable {n m k : ℕ} {r : ℝ}

lemma ex_bound (f : Cube n → ℝ) {b : ℝ} (h : ∀ x, |f x| ≤ b) : |Ex f| ≤ b :=
  (abs_Ex_le _).trans ((Ex_mono h).trans_eq (Ex_const b))

lemma radial (s : Cube k → ℝ) (a : Fin n → ℝ) :
    dot a (vec fun x => resp a (s x)) = Ex (fun x => rad a (s x)) := by
  simp only [rad, Ex_mul_lin, vec, coef, dot, Ex_sum, Ex_mul_left]

lemma rad_one (s : Cube k → ℝ) (a : Fin n → ℝ) (ha : Regular a r) :
    |Ex (fun x => rad a (s x))| ≤ 1 := by
  refine ex_bound _ fun x => abs_le_of_sq_le_sq ?_ zero_le_one
  have h := Ex_cs (resp a (s x)) (lin a)
  rw [Ex_sq, ha.unit, mul_one] at h
  refine h.trans ?_
  rw [← Ex_const (n := n) ((1:ℝ)^2)]
  exact Ex_mono fun y => sq_bound (abs_sign_le _)

lemma equal_vec (s : Cube k → ℝ) (c : ℝ) (i j : Fin n) :
    vec (fun x => resp (fun _ => c) (s x)) i = vec (fun x => resp (fun _ => c) (s x)) j := by
  refine Ex_congr fun x => ?_
  unfold coef resp
  rw [← Ex_equiv (Equiv.arrowCongr (Equiv.swap i j) (Equiv.refl Bool))]
  refine Ex_congr fun y => ?_
  have h : lin (fun _ => c) (Equiv.arrowCongr (Equiv.swap i j) (Equiv.refl Bool) y) = lin (fun _ => c) y := by
    simp only [lin, Equiv.arrowCongr_apply, Equiv.coe_refl, Function.comp_apply, id]
    exact Equiv.sum_comp (Equiv.swap i j).symm fun l => c * sg (y l)
  dsimp only
  rw [h]; simp

lemma constant_exact (s : Cube k → ℝ) (c : ℝ) (hb : Regular (fun _ : Fin m => c) r) :
    let b := fun _ : Fin m => c
    let v := vec fun x => resp b (s x)
    dot v v = (Ex fun x => rad b (s x)) ^ 2 := by
  intro b v
  have he : (dot b v) • b = v := by
    funext i
    rw [Pi.smul_apply, smul_eq_mul]
    calc dot b v * b i = dot b b * v i := by
          unfold dot
          rw [sum_mul, sum_mul]
          refine sum_congr rfl fun j _ => ?_
          have hj : v j = v i := equal_vec s c j i
          rw [hj]; unfold b; ring
      _ = _ := by rw [hb.unit, one_mul]
  rw [← radial, sq]
  exact (congrArg (fun w => dot w v) he.symm).trans (dot_smul_left _ _ _)

lemma compare_vec (s : Cube k → ℝ) (hr : 1 ≤ r) (a : Fin n → ℝ) (ha : Regular a r)
    (c : ℝ) (hb : Regular (fun _ : Fin m => c) r) :
    let v := vec fun x => resp a (s x)
    let w := vec fun x => resp (fun _ : Fin m => c) (s x)
    dot w w ≤ dot v v + 40 / r := by
  intro v w
  let b := fun _ : Fin m => c
  let u := Ex fun x => rad a (s x)
  let t := Ex fun x => rad b (s x)
  have hu : u ^ 2 ≤ dot v v := by
    unfold u
    rw [← radial]
    exact (dot_cs _ _).trans_eq (by rw [ha.unit, one_mul])
  have ht : dot w w = t ^ 2 := constant_exact s c hb
  have hd : |t - u| ≤ 20 / r := by
    unfold t u
    rw [← Ex_sub]
    exact ex_bound _ fun x => rad_diff hr hb ha _
  have hs : |t + u| ≤ 1 + 1 := (abs_add_le _ _).trans (add_le_add (rad_one s b hb) (rad_one s a ha))
  have h := mul_le_mul hd hs (abs_nonneg _) ((abs_nonneg _).trans hd)
  rw [← abs_mul, sub_mul, mul_add, mul_add] at h
  linarith [(le_abs_self _).trans h, show 40 / r = 2 * (20 / r) by ring]

lemma compare_blocks (s : Cube k → ℝ) (hr : 1 ≤ r) (a : Fin n → ℝ) (ha : Regular a r)
    (c : ℝ) (hb : Regular (fun _ : Fin m => c) r) :
    let b := fun _ : Fin m => c
    Y.blockWeight (fun x => resp b (s x)) +
      (Ex fun x => Ex fun y => if lin b y + s x = 0 then 1 else (0:ℝ)) ^ 2 ≤
      Y.blockWeight (fun x => resp a (s x)) + 82 / r := by
  intro b
  let f := fun x => resp b (s x)
  let g := fun x => resp a (s x)
  let p := fun x => Ex fun y => if lin b y + s x = 0 then 1 else (0:ℝ)
  have hr0 : 0 < r := by linarith
  have hd : 14 / r ^ 2 ≤ 14 / r := by gcongr; nlinarith
  have ht : (Ex p) ^ 2 ≤ 14 / r := by
    have h1 : Ex p ≤ 14 / r := (Ex_mono (fun x => tie_bound hr hb (s x))).trans
      ((Ex_const _).le.trans hd)
    have h2 : Ex p ≤ 1 := by
      rw [← Ex_const (n := k) 1]
      refine Ex_mono fun x => ?_
      rw [← Ex_const (n := m) 1]
      exact Ex_mono fun y => by split <;> norm_num
    have h0 : 0 ≤ Ex p := Ex_nonneg fun x => Ex_nonneg fun y => by split <;> norm_num
    nlinarith
  have hc : mass (avg f) ≤ mass (avg g) + 2 * (14 / r) := by
    refine mass_compare _ _ (fun x => ex_bound _ (fun _ => abs_sign_le _)) (by positivity) ?_
    rw [← Ex_const (n := k) ((14 / r)^2)]
    exact Ex_mono fun x => sq_bound ((mean_diff hr hb ha (s x)).trans hd)
  have hv : dot (vec f) (vec f) ≤ dot (vec g) (vec g) + 40 / r := compare_vec s hr a ha c hb
  change Y.blockWeight f + (Ex p) ^ 2 ≤ Y.blockWeight g + 82 / r
  rw [split_weight, split_weight]
  linarith [show 82 / r = 3 * (14 / r) + 40 / r by ring]

end
end Halfspace.R
