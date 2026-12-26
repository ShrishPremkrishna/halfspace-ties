import Half.YbVariance

/-! # The third absolute moment on the slice times the free cube -/

namespace Halfspace.Y
open Real Finset
noncomputable section
variable {n q : ℕ} {a : Fin n → ℝ} {b : Fin q → ℝ}

lemma third_raw (hn : 4 ≤ n) (he : Even n) (ha : ∑ i, a i = 0) (b : Fin q → ℝ) :
    E (fun x y => |form a b x y|^3) ≤ 2*(dot a a + dot b b)*E (fun x y => |form a b x y|) +
      2/n*E (fun x y => |form a b x y| *(lin a x.val)^2) := by
  have h (x : Slice n) (y : Cube q) :
      (form a b x y)^2 * op (fun x y => |form a b x y|) x y ≤ |form a b x y|^3 := by
    have h := op_abs (form a b) x y
    rw [op_form hn he ha b, sign_mul_self'] at h
    exact (mul_le_mul_of_nonneg_left h (sq_nonneg _)).trans (le_of_eq (by rw [← sq_abs]; ring))
  have h' (x : Slice n) (y : Cube q) :
      |form a b x y| * op (fun x y => form a b x y ^ 2) x y =
      2 * |form a b x y|^3 - 2*(dot a a + dot b b)*|form a b x y| -
      2/n*(|form a b x y| *(lin a x.val)^2) := by
    rw [op_sq, op_form hn he ha b, gamma_form hn he ha b]
    have hh := sq_abs (form a b x y)
    linear_combination -2 * |form a b x y| * hh
  have hh := E_mono h
  rw [op_symm, E_congr h', E_sub, E_sub, E_mul_left, E_mul_left, E_mul_left] at hh
  linarith

lemma third_slice (hn : 4 ≤ n) (he : Even n) (ha : ∑ i, a i = 0) :
    sm (fun x : Slice n => |lin a x.val|^3) ≤ 2*n*dot a a/(n-2) * sm (fun x : Slice n => |lin a x.val|) := by
  have h := third_raw hn he ha (0 : Fin 0 → ℝ)
  have he' (u : ℝ) : |u| * u^2 = |u|^3 := by rw [← sq_abs u]; ring
  simp only [form, lin_zero, dot_zero_left, add_zero, he', E_pure] at h
  apply third_pure (by exact_mod_cast (show 3 ≤ n by omega) : (3:ℝ) ≤ n)
  simpa using h

lemma free_shift (b : Fin q → ℝ) (t : ℝ) :
    Ex (fun y => |t + lin b y|) = Ex (fun y => max |t| |lin b y|) := by
  have hh := Ex_equiv neg (fun y => |t + lin b y|)
  have h (y : Cube q) : |t + lin b (neg y)| + |t + lin b y| = 2 * max |t| |lin b y| := by
    rw [lin_neg]; simp only [abs_eq_max_neg]; grind
  have hi := Ex_congr h
  rw [Ex_add, Ex_mul_left, hh] at hi; linarith

lemma tilted (u g : Slice n → ℝ)
    (h : ∀ x y, (u x ^ 2 - u y ^ 2) * (u y * g x - u x * g y) ≤ 0) :
    sm (fun x => g x * u x^2) * sm u ≤ sm g * sm (fun x => u x^3) := by
  have hh (x y : Slice n) : g x * u x^2 * u y + g y * u y^2 * u x ≤ g x * u y^3 + g y * u x^3 := by
    linarith [h x y]
  have hi := sm_mono fun x => sm_mono (hh x)
  simp only [sm_add, sm_mul, sm_mul'] at hi
  linarith

lemma sm_pos {f : Slice n → ℝ} (hf : ∀ x, 0 ≤ f x) (x : Slice n) (hx : 0 < f x) : 0 < sm f := by
  rw [sm,E]
  simp only [Ex_const]
  exact div_pos (sum_pos' (fun _ _ => hf _) ⟨x,mem_univ _,hx⟩) (slice_pos n)

lemma tilted_bound (hn : 4 ≤ n) (he : Even n) (ha : ∑ i, a i = 0) (b : Fin q → ℝ) :
    E (fun x y => |form a b x y| *(lin a x.val)^2) ≤
      2*n*dot a a/(n-2)*E (fun x y => |form a b x y|) := by
  let u : Slice n → ℝ := fun x => |lin a x.val|
  let g : Slice n → ℝ := fun x => Ex (fun y => max (u x) |lin b y|)
  have hu (x) : 0 ≤ u x := abs_nonneg _
  have hg (x) : 0 ≤ g x := Ex_nonneg fun _ => (hu x).trans (le_max_left _ _)
  have ht (x y : Slice n) : (u x^2-u y^2)*(u y*g x-u x*g y) ≤ 0 := by
    unfold g
    rw [← Ex_mul_left, ← Ex_mul_left, ← Ex_sub, ← Ex_mul_left]
    exact (Ex_mono fun z => max_anticorr _ _ |lin b z| (hu x) (hu y)).trans (Ex_const _).le
  rw [E_sm, E_sm]
  simp only [form, Ex_mul_right, free_shift]
  have he' (x : Slice n) : lin a x.val ^ 2 = u x ^ 2 := (sq_abs _).symm
  simp only [he']
  change sm (fun x => g x * u x ^ 2) ≤ 2*n*dot a a/(n-2)*sm g
  by_cases h : ∃ x, 0 < u x
  · obtain ⟨x,hx⟩ := h
    apply le_of_mul_le_mul_right _ (sm_pos hu x hx)
    refine (tilted u g ht).trans ((mul_le_mul_of_nonneg_left (third_slice hn he ha)
      (sm_nn hg)).trans (le_of_eq ?_))
    change sm g * (2*n*dot a a/(n-2)*sm u) = _
    ring
  · push Not at h
    have hz (x) := le_antisymm (h x) (hu x)
    have h₂ : 0 < (n:ℝ)-2 := by have : (4:ℝ) ≤ n := by exact_mod_cast hn
                                linarith
    simp only [hz, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sm_const]
    have := dot_self_nonneg a
    have := sm_nn hg
    positivity

theorem form_third (hn : 4 ≤ n) (he : Even n) (ha : ∑ i, a i = 0) (b : Fin q → ℝ) :
    E (fun x y => |form a b x y|^3) ≤ 2*(dot b b+n*dot a a/(n-2))*E (fun x y => |form a b x y|) :=
  third_absorb (by exact_mod_cast (show 3 ≤ n by omega)) (tilted_bound hn he ha b) (third_raw hn he ha b)

end
end Halfspace.Y
