import Half.YbSwap
import Half.YbMomAlg
import Half.YaMean

/-! # The swap and flip operator on the product -/

namespace Halfspace.Y
open Real Finset
noncomputable section
variable {n q : ℕ} {a : Fin n → ℝ} {b : Fin q → ℝ}

abbrev Move (n q : ℕ) := (Fin n × Fin n) ⊕ Fin q
abbrev TestFn (n q : ℕ) := Slice n → Cube q → ℝ

def step (m : Move n q) (f : TestFn n q) : TestFn n q :=
  match m with
  | .inl (i,j) => fun x y => f (permSlice (Equiv.swap i j) x) y
  | .inr l => fun x y => f x (fl l y)

def rate (m : Move n q) : ℝ :=
  match m with
  | .inl _ => 1 / (2*n)
  | .inr _ => 1 / 2

lemma rate_nn (m : Move n q) : 0 ≤ rate m := by cases m <;> simp only [rate] <;> positivity

def changeAt (m : Move n q) (f : TestFn n q) (x : Slice n) (y : Cube q) : ℝ :=
  f x y - step m f x y

def op (f : TestFn n q) (x : Slice n) (y : Cube q) : ℝ :=
  ∑ m : Move n q, rate m * changeAt m f x y

def gamma (f : TestFn n q) (r : ℕ) (x : Slice n) (y : Cube q) : ℝ :=
  ∑ m : Move n q, rate m * (changeAt m f x y)^r

lemma step_mean (m : Move n q) (f : TestFn n q) : E (step m f) = E f := by
  rcases m with ⟨i,j⟩|l
  · exact E_equiv _ f
  · exact E_free_equiv _ f

lemma step_involutive (m : Move n q) (f : TestFn n q) : step m (step m f) = f := by
  funext x y
  rcases m with ⟨i,j⟩|l
  · have h : permSlice (Equiv.swap i j) (permSlice (Equiv.swap i j) x) = x := by
      apply Subtype.ext; funext u
      change x.val (Equiv.swap i j (Equiv.swap i j u)) = _
      simp
    change f (permSlice (Equiv.swap i j) (permSlice (Equiv.swap i j) x)) y = _
    rw [h]
  · change f x (fl l (fl l y)) = _
    rw [show fl l (fl l y) = y from (fl l).left_inv y]

lemma exchange (m : Move n q) (f g : TestFn n q) (F : ℝ → ℝ → ℝ → ℝ) :
    E (fun x y => F (f x y) (step m f x y) (step m g x y)) =
      E (fun x y => F (step m f x y) (f x y) (g x y)) := by
  rw [← step_mean m (fun x y => F (f x y) (step m f x y) (step m g x y))]
  have hh : step m (fun x y => F (f x y) (step m f x y) (step m g x y)) =
      fun x y => F (step m f x y) (step m (step m f) x y) (step m (step m g) x y) := by
    rcases m with ⟨i,j⟩|l <;> rfl
  rw [hh, step_involutive, step_involutive]

lemma op_symm (f g : TestFn n q) :
    E (fun x y => f x y * op g x y) = E (fun x y => g x y * op f x y) := by
  simp only [op, mul_sum, E_sum]
  refine sum_congr rfl fun m _ => ?_
  have h := exchange m f g (fun a _ b => a*b)
  simp only [changeAt, mul_left_comm (f _ _) (rate m), mul_left_comm (g _ _) (rate m), E_mul_left,
    mul_sub, E_sub, h]
  simp only [mul_comm (g _ _)]

lemma op_form (hn : 4 ≤ n) (he : Even n) (ha : ∑ i, a i = 0) (b : Fin q → ℝ) :
    op (form a b) = form a b := by
  funext x y
  have hs (i j : Fin n) : changeAt (.inl (i,j)) (form a b) x y =
      (a i-a j)*(sg (x.val i)-sg (x.val j)) := by
    simp only [changeAt, step, form, add_sub_add_right_eq_sub]
    exact swap_diff _ _ _ _
  have hf (l : Fin q) : changeAt (.inr l) (form a b) x y = lin b y - lin b (fl l y) := by
    simp [changeAt, step, form]
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  rw [op, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [hs, hf, rate, ← mul_sum, swaps_sum ha (slice_sum he x), flips_sum, form]
  field_simp

lemma gamma_form (hn : 4 ≤ n) (he : Even n) (ha : ∑ i, a i = 0) (b : Fin q → ℝ) (x : Slice n) (y : Cube q) :
    gamma (form a b) 2 x y = 2*(dot a a + dot b b) + 2/n*(lin a x.val)^2 := by
  have hs (i j : Fin n) : changeAt (.inl (i,j)) (form a b) x y =
      (a i-a j)*(sg (x.val i)-sg (x.val j)) := by
    simp only [changeAt, step, form, add_sub_add_right_eq_sub]
    exact swap_diff _ _ _ _
  have hf (l : Fin q) : changeAt (.inr l) (form a b) x y = lin b y - lin b (fl l y) := by
    simp [changeAt, step, form]
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  rw [gamma, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [hs, hf, rate, ← mul_sum, swaps_sq ha (slice_sum he x), flips_sq]
  field_simp; ring

lemma op_sq (f : TestFn n q) (x : Slice n) (y : Cube q) :
    op (fun x y => f x y ^ 2) x y = 2 * f x y * op f x y - gamma f 2 x y := by
  rw [op, op, gamma, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun m _ => ?_
  have h : step m (fun x y => f x y ^ 2) x y = step m f x y ^ 2 := by rcases m with ⟨i,j⟩|l <;> rfl
  simp only [changeAt, h]; ring

lemma op_abs (f : TestFn n q) (x : Slice n) (y : Cube q) :
    op (fun x y => |f x y|) x y ≤ Real.sign (f x y) * op f x y := by
  rw [op, op, mul_sum]
  refine sum_le_sum fun m _ => ?_
  have h : step m (fun x y => |f x y|) x y = |step m f x y| := by rcases m with ⟨i,j⟩|l <;> rfl
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (rate_nn m)
  simp only [changeAt, h, mul_sub, sign_mul_self']
  have hh := mul_le_of_le_one_left (abs_nonneg (step m f x y)) (abs_sign_le (f x y))
  rw [← abs_mul] at hh
  linarith [le_abs_self (Real.sign (f x y) * step m f x y)]

end
end Halfspace.Y
