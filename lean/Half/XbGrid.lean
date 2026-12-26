import Half.XbTransfer

/-! # The finite parity grid and its accumulated comparison error -/

namespace Halfspace.X
open Real Finset
noncomputable section

lemma grid_sum (p : Fin 2) (f : ℤ → ℝ) :
    ∑ j ∈ grid p, f j = (if p = 0 then f 0 else 0) + ∑ j ∈ Tl p 22, (f j + f (-(j:ℤ))) := by
  let T := Tl p 22
  let U := T.image (fun j : ℕ => (j:ℤ))
  let V := T.image (fun j : ℕ => -(j:ℤ))
  let Z : Finset ℤ := if p = 0 then {0} else ∅
  have hu (i : ℤ) : i ∈ U ↔ 1 ≤ i ∧ i ≤ 22 ∧ i % 2 = (p:ℕ) := by
    simp only [U,T,Tl,mem_image,mem_filter,mem_Icc]
    constructor
    · rintro ⟨j,h,rfl⟩; omega
    · intro h; exact ⟨i.toNat, by omega⟩
  have hv (i : ℤ) : i ∈ V ↔ -22 ≤ i ∧ i ≤ -1 ∧ i % 2 = (p:ℕ) := by
    simp only [V,T,Tl,mem_image,mem_filter,mem_Icc]
    constructor
    · rintro ⟨j,h,rfl⟩; omega
    · intro h; exact ⟨(-i).toNat, by omega⟩
  have hz (i : ℤ) : i ∈ Z ↔ p = 0 ∧ i = 0 := by unfold Z; split <;> simp_all only [mem_singleton, notMem_empty, false_and, true_and]
  have he : grid p = Z ∪ (U ∪ V) := by
    ext i
    simp only [grid, mem_filter,mem_Icc,mem_union,hu,hv,hz]; omega
  have h1 : Disjoint Z (U ∪ V) := disjoint_left.mpr fun i hi hj => by
    simp only [mem_union, hu,hv,hz] at hi hj; omega
  have h2 : Disjoint U V := disjoint_left.mpr fun i hi hj => by rw [hu] at hi; rw [hv] at hj; omega
  rw [he, sum_union h1, sum_union h2, sum_add_distrib]
  have hz' : ∑ j ∈ Z, f j = if p = 0 then f 0 else 0 := by unfold Z; split <;> simp
  rw [hz']
  unfold U V
  rw [sum_image (by intro i _ j _ he; simpa using he), sum_image (by intro i _ j _ he; simpa using he)]

lemma hinge_pair (y : ℝ) {m : ℤ} (hm : 0 < m) :
    hinge m y + hinge (-m) y = 2 * max (|y| - (m:ℝ)) 0 := by
  have h : (0:ℝ) < m := by exact_mod_cast hm
  rw [hinge, hinge, Int.cast_neg, Real.sign_of_pos h, Real.sign_of_neg (neg_lt_zero.mpr h)]
  simp only [abs_eq_max_neg]
  grind

lemma total_lower (p : Fin 2) (y : ℝ) :
    H p y ≤ total p y + (if 22 < |y| then y ^ 2 else 0) := by
  have h := H_trunc p y 22
  rw [total, grid_sum]
  have he : hinge 0 y = |y| := by simp [hinge]
  rw [he, sum_congr (s₁ := Tl p 22) rfl fun j hj => hinge_pair y (m := j) (by exact_mod_cast one_le_Tl hj)]
  simpa [Tl] using h

lemma grid_steps (p : Fin 2) :
    ∑ j ∈ grid p, (↑(|j - (p.val:ℤ)| / 2 : ℤ) : ℝ) ≤ 132 := by
  have h : ∑ j ∈ grid p, |j - (p.val:ℤ)| / 2 ≤ (132:ℤ) := by
    fin_cases p <;> decide +kernel
  exact_mod_cast h

variable {n : ℕ} {k : Fin n → ℤ} {p : Fin 2} {d C : ℝ}

lemma grid_move (h : Profile k p d) (B : ℤ → Cube n → ℝ) (hc : 0 ≤ C)
    (hs : ∀ j ∈ grid p, Step k (B j) C) :
    |(∑ j ∈ grid p, E k j (B j)) - E k p.val (fun x => ∑ j ∈ grid p, B j x)| ≤ 132 * (C*z k) := by
  rw [E_sum, ← sum_sub_distrib]
  have hz := zpos h.pos
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right (grid_steps p) (by positivity : 0 ≤ C*z k)))
  rw [sum_mul]
  exact sum_le_sum fun j hj => (hs j hj).abs_dist j p.val (by have := (mem_filter.mp hj).2; omega)

lemma hinge_nn (j : ℤ) (y : ℝ) : 0 ≤ hinge j y := by simpa using hinge_support j y 0

lemma sum_hinge_le (h : Profile k p d) (w : Fin n → ℝ) :
    ∑ j ∈ grid p, E k j (fun x => hinge j (lin w x)) ≤
      Ex (fun x => |lin (kr k + w) x| - |lin (kr k) x| - Real.sign (lin (kr k) x) * lin w x) / P k := by
  simp only [E, ← sum_div, ← Ex_sum]
  refine div_le_div_of_nonneg_right (Ex_mono fun x => ?_) (Ppos h.pos).le
  obtain ⟨l,he,hl⟩ := int_level h x
  rw [lin_add, he]
  change _ ≤ hinge l (lin w x)
  simp only [level, he, Int.cast_inj, mul_ite, mul_one, mul_zero, sum_ite_eq]
  split_ifs <;> first | exact le_rfl | exact hinge_nn _ _

end
end Halfspace.X
