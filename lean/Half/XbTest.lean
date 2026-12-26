import Half.XbSteps
import Half.CaseI

/-! # Supporting slopes of the truncated sum of hinges -/

namespace Halfspace.X
open Real Finset
noncomputable section

def grid (p : Fin 2) (r : ℕ := 22) : Finset ℤ :=
  (Icc (-(r : ℤ)) (r : ℤ)).filter (fun j => j % 2 = ((p : ℕ) : ℤ))

def hinge (j : ℤ) (y : ℝ) : ℝ := |(j : ℝ) + y| - |(j : ℝ)| - Real.sign j * y
def slope (j : ℤ) (y : ℝ) : ℝ := Real.sign ((j : ℝ) + y) - Real.sign j
def total (p : Fin 2) (y : ℝ) : ℝ := ∑ j ∈ grid p, hinge j y
def grad (p : Fin 2) (y : ℝ) : ℝ := ∑ j ∈ grid p, slope j y

def Supports (ψ h : ℝ → ℝ) : Prop := ∀ x y, h y * (x-y) ≤ ψ x - ψ y

lemma sign_support : Supports (fun x => |x|) Real.sign := by
  intro x y
  rw [mul_sub, sign_mul_self']
  refine sub_le_sub ((le_abs_self _).trans (by
    rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (abs_sign_le _))) le_rfl

lemma Supports.mono {ψ h : ℝ → ℝ} (hs : Supports ψ h) : Monotone h := by
  intro x y hxy
  rcases hxy.eq_or_lt with rfl | hxy
  · exact le_rfl
  exact le_of_mul_le_mul_right (by linarith [hs x y, hs y x]) (sub_pos.mpr hxy)

lemma Supports.lip {ψ h : ℝ → ℝ} (hs : Supports ψ h) (x y M : ℝ)
    (hx : |h x| ≤ M) (hy : |h y| ≤ M) : |ψ x - ψ y| ≤ |x-y| * M := by
  have hh (s t : ℝ) (ht : |h t| ≤ M) : ψ t - ψ s ≤ |s-t| * M := by
    calc _ ≤ -(h t * (s-t)) := by linarith [hs s t]
      _ ≤ |h t * (s-t)| := neg_le_abs _
      _ ≤ _ := by rw [abs_mul, mul_comm]; gcongr
  exact abs_sub_le_iff.mpr ⟨by simpa [abs_sub_comm y x] using hh y x hx, hh x y hy⟩

lemma hinge_support (j : ℤ) : Supports (hinge j) (slope j) := by
  intro x y
  unfold hinge slope
  linarith [sign_support (j+x) (j+y)]

lemma total_support (p : Fin 2) : Supports (total p) (grad p) := by
  intro x y
  rw [grad, sum_mul, total, total, ← sum_sub_distrib]
  exact sum_le_sum fun j _ => hinge_support j x y

lemma slope_abs (j : ℤ) (y : ℝ) : |slope j y| ≤ 2 :=
  (abs_sub _ _).trans (by linarith [abs_sign_le (j+y), abs_sign_le j])

lemma hinge_lip (j : ℤ) (x y : ℝ) : |hinge j x - hinge j y| ≤ |x-y| * 2 :=
  (hinge_support j).lip x y _ (slope_abs _ _) (slope_abs _ _)

@[simp] lemma hinge_zero (j : ℤ) : hinge j 0 = 0 := by simp [hinge]
@[simp] lemma slope_zero (j : ℤ) : slope j 0 = 0 := by simp [slope]
@[simp] lemma total_zero (p : Fin 2) : total p 0 = 0 := by simp [total]

lemma grid_int (p : Fin 2) (m : ℤ) (r : ℕ) (hm : |m| ≤ r) :
    ∑ j ∈ grid p r, slope j m = (m : ℝ) := by
  have h := sign_sum (p : ℕ) (by omega) r m hm
  simp only [grid, slope, ← Int.cast_add, Real.sign_intCast, ← Int.cast_sub, ← Int.cast_sum, h]

lemma grad_int (p : Fin 2) (m : ℤ) : |grad p m| ≤ |(m : ℝ)| := by
  let r := m.natAbs + 22
  have hi : grid p ⊆ grid p r := by
    intro j hj
    simp only [grid, mem_filter, mem_Icc] at *
    unfold r; omega
  have he := grid_int p m r (by unfold r; rw [← Int.natCast_natAbs]; omega)
  have hh (j : ℤ) : Monotone (slope j) := (hinge_support j).mono
  rcases le_total (0:ℝ) m with hm | hm
  · have h (j : ℤ) : 0 ≤ slope j m := by simpa using hh j hm
    rw [abs_of_nonneg hm, abs_of_nonneg (show 0 ≤ grad p m from sum_nonneg fun j _ => h j)]
    exact (sum_le_sum_of_subset_of_nonneg hi fun j _ _ => h j).trans he.le
  · have h (j : ℤ) : slope j m ≤ 0 := by simpa using hh j hm
    rw [abs_of_nonpos hm, abs_of_nonpos (show grad p m ≤ 0 from sum_nonpos fun j _ => h j), neg_le_neg_iff]
    exact he.ge.trans (sum_le_sum_of_subset_of_nonpos hi fun j _ _ => h j)

lemma grad_abs (p : Fin 2) (y : ℝ) : |grad p y| ≤ 1 + |y| := by
  have hh := (total_support p).mono
  have h₁ := hh (Int.floor_le y)
  have h₂ := hh (Int.le_ceil y)
  have h₃ : |(⌊y⌋ : ℝ)| ≤ 1 + |y| := by
    rw [abs_le]; constructor <;> linarith [Int.floor_le y, Int.lt_floor_add_one y, le_abs_self y, neg_abs_le y]
  have h₄ : |(⌈y⌉ : ℝ)| ≤ 1 + |y| := by
    rw [abs_le]; constructor <;> linarith [Int.le_ceil y, Int.ceil_lt_add_one y, le_abs_self y, neg_abs_le y]
  rw [abs_le]
  exact ⟨(abs_le.mp ((grad_int p _).trans h₃)).1.trans h₁, h₂.trans (abs_le.mp ((grad_int p _).trans h₄)).2⟩

lemma grad_jump (p : Fin 2) {x y : ℝ} (hxy : |x-y| ≤ 1) : |grad p x - grad p y| ≤ 2 := by
  have h (j : ℤ) (hj : slope j x - slope j y ≠ 0) : -max x y ≤ (j : ℝ) ∧ (j : ℝ) ≤ -min x y := by
    unfold slope at hj
    constructor
    · by_contra! hn
      rw [Real.sign_of_neg (by linarith [le_max_left x y] : (j:ℝ)+x < 0),
        Real.sign_of_neg (by linarith [le_max_right x y] : (j:ℝ)+y < 0)] at hj
      exact hj (sub_self _)
    · by_contra! hn
      rw [Real.sign_of_pos (by linarith [min_le_left x y] : 0 < (j:ℝ)+x),
        Real.sign_of_pos (by linarith [min_le_right x y] : 0 < (j:ℝ)+y)] at hj
      exact hj (sub_self _)
  rw [grad, grad, ← sum_sub_distrib]
  by_cases hn : ∃ j ∈ grid p, slope j x - slope j y ≠ 0
  · obtain ⟨j,hj,hj'⟩ := hn
    rw [sum_eq_single_of_mem j hj]
    · rw [slope, slope, sub_sub_sub_cancel_right]
      exact (abs_sub _ _).trans (by linarith [abs_sign_le (j+x), abs_sign_le (j+y)])
    intro i hi hij
    by_contra hi'
    have hd : (i:ℝ) ≤ j + 1 ∧ (j:ℝ) ≤ i + 1 := by
      have h₁ := h i hi'
      have h₂ := h j hj'
      have h₃ := abs_le.mp hxy
      cases le_total x y with
      | inl ht => rw [max_eq_right ht, min_eq_left ht] at h₁ h₂; constructor <;> linarith
      | inr ht => rw [max_eq_left ht, min_eq_right ht] at h₁ h₂; constructor <;> linarith
    have he : i ≤ j + 1 ∧ j ≤ i + 1 := by exact_mod_cast hd
    have := (mem_filter.mp hi).2
    have := (mem_filter.mp hj).2
    omega
  · push Not at hn
    rw [sum_eq_zero hn]; norm_num

def rescale (s : ℝ) (ψ : ℝ → ℝ) (x : ℝ) := ψ (s*x) / s

lemma rescale_support {ψ h : ℝ → ℝ} (hs : Supports ψ h) {s : ℝ} (hs' : 0 < s) :
    Supports (rescale s ψ) (fun x => h (s*x)) := by
  intro x y
  rw [rescale, rescale, ← sub_div, le_div_iff₀ hs']
  linarith [hs (s*x) (s*y)]

lemma rescale_test {s : ℝ} (hs : 0 < s) (j : ℤ) : Test (rescale s (hinge j)) 0 2 0 := by
  have h (x y : ℝ) := (rescale_support (hinge_support j) hs).lip x y 2 (slope_abs _ _) (slope_abs _ _)
  refine ⟨le_rfl, by norm_num, le_rfl, fun x => ?_, fun x y => by simpa using h x y⟩
  simpa [rescale, mul_comm] using h x 0

lemma rescale_total {s : ℝ} (hs : 0 < s) (hs' : s ≤ 3.2) (p : Fin 2) :
    Test (rescale s (total p)) 0 1 3.2 := by
  have h (x : ℝ) : |grad p (s*x)| ≤ 1 + 3.2 * |x| := by
    refine (grad_abs p _).trans ?_
    rw [abs_mul, abs_of_pos hs]; gcongr
  have hg := rescale_support (total_support p) hs
  refine ⟨le_rfl, by norm_num, by norm_num, fun x => ?_, fun x y => ?_⟩
  · have h' := hg.lip x 0 _ (h x) ((h 0).trans (by simp; positivity))
    rw [show rescale s (total p) 0 = 0 by simp [rescale], sub_zero, sub_zero] at h'
    nlinarith [sq_abs x]
  · apply hg.lip
    · exact (h x).trans (by gcongr <;> norm_num)
    · exact (h y).trans (by gcongr <;> norm_num)

end
end Halfspace.X
