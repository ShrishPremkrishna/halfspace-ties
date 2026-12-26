import Half.YSlice

/-! # Finite averages on a balanced slice times a free cube -/

namespace Halfspace.Y
open Real Finset
noncomputable section

variable {n q : ℕ}

lemma slice_card (n : ℕ) : Fintype.card (Slice n) = n.choose (n / 2) := by
  unfold Slice
  rw [Fintype.card_subtype, card_plus]

lemma slice_pos (n : ℕ) : 0 < (Fintype.card (Slice n) : ℝ) := by
  rw [slice_card]
  exact_mod_cast Nat.choose_pos (Nat.div_le_self n 2)

lemma slice_nonempty (n : ℕ) : Nonempty (Slice n) :=
  Fintype.card_pos_iff.mp (by exact_mod_cast slice_pos n)

lemma pn_pos (n : ℕ) : 0 < pn n := by
  unfold pn
  rw [← slice_card]
  exact div_pos (slice_pos n) (by positivity)

lemma slice_sum (hn : Even n) (x : Slice n) : ∑ i, sg (x.val i) = 0 := by
  have he := lin_one x.val
  rw [x.property, show 2 * ((n / 2 : ℕ) : ℝ) = n by exact_mod_cast Nat.mul_div_cancel' hn.two_dvd] at he
  simpa [lin] using he

lemma perm_true (e : Equiv.Perm (Fin n)) (x : Cube n) :
    #{i | x (e i) = true} = #{i | x i = true} := by
  exact card_equiv e (by simp)

def permSlice (e : Equiv.Perm (Fin n)) : Equiv.Perm (Slice n) where
  toFun x := ⟨fun i => x.val (e i), (perm_true e x.val).trans x.property⟩
  invFun x := ⟨fun i => x.val (e.symm i), (perm_true e.symm x.val).trans x.property⟩
  left_inv x := Subtype.ext (funext fun i => by simp)
  right_inv x := Subtype.ext (funext fun i => by simp)

@[simp] lemma permSlice_apply (e : Equiv.Perm (Fin n)) (x : Slice n) (i : Fin n) :
    (permSlice e x).val i = x.val (e i) := rfl

section Mean
variable (f g : Slice n → Cube q → ℝ) (r : ℝ)

lemma E_add : E (fun x y => f x y + g x y) = E f + E g := by simp only [E, Ex_add, sum_add_distrib, add_div]
lemma E_sub : E (fun x y => f x y - g x y) = E f - E g := by simp only [E, Ex_sub, sum_sub_distrib, sub_div]
lemma E_neg : E (fun x y => -f x y) = -E f := by simp only [E, Ex_neg, sum_neg_distrib, neg_div]
lemma E_mul_left : E (fun x y => r * f x y) = r * E f := by simp only [E, Ex_mul_left, ← mul_sum, mul_div_assoc]
lemma E_mul_right : E (fun x y => f x y * r) = E f * r := by simp only [E, Ex_mul_right, ← sum_mul, div_mul_eq_mul_div]
lemma E_div : E (fun x y => f x y / r) = E f / r := by simp only [div_eq_mul_inv, E_mul_right]

@[simp] lemma E_const : E (fun (_ : Slice n) (_ : Cube q) => r) = r := by
  simp only [E, Ex_const, sum_const, card_univ, nsmul_eq_mul]
  have := slice_pos n
  field_simp

lemma E_sum {ι : Type*} (s : Finset ι) (F : ι → Slice n → Cube q → ℝ) :
    E (fun x y => ∑ i ∈ s, F i x y) = ∑ i ∈ s, E (F i) := by
  simp only [E, Ex_sum]
  rw [sum_comm, sum_div]

lemma E_equiv (e : Equiv.Perm (Slice n)) (f : Slice n → Cube q → ℝ) :
    E (fun x y => f (e x) y) = E f := by
  unfold E
  rw [Equiv.sum_comp e (fun x => Ex (f x))]

lemma E_free_equiv (e : Equiv.Perm (Cube q)) (f : Slice n → Cube q → ℝ) :
    E (fun x y => f x (e y)) = E f := by simp only [E, Ex_equiv]

lemma E_prod : E f = (∑ z : Slice n × Cube q, f z.1 z.2) / (2 ^ q * Fintype.card (Slice n)) := by
  rw [Fintype.sum_prod_type, E]
  simp only [Ex, ← sum_div]
  ring

lemma E_cs : E (fun x y => f x y * g x y) ^ 2 ≤
    E (fun x y => f x y ^ 2) * E (fun x y => g x y ^ 2) := by
  rw [E_prod, E_prod, E_prod, div_pow, div_mul_div_comm, ← sq]
  exact div_le_div_of_nonneg_right (sum_mul_sq_le_sq_mul_sq _ _ _) (sq_nonneg _)

variable {f g}

lemma E_congr (h : ∀ x y, f x y = g x y) : E f = E g := by rw [funext fun x => funext (h x)]
lemma E_mono (h : ∀ x y, f x y ≤ g x y) : E f ≤ E g :=
  div_le_div_of_nonneg_right (sum_le_sum fun i _ => Ex_mono (h i)) (slice_pos n).le
lemma E_nonneg (h : ∀ x y, 0 ≤ f x y) : 0 ≤ E f :=
  div_nonneg (sum_nonneg fun x _ => Ex_nonneg (h x)) (slice_pos n).le

end Mean

end
end Halfspace.Y
