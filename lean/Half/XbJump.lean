import Half.XbEdge

/-! # Count the levels that cross zero, then move each to the central level -/

namespace Halfspace.X
open Real Finset
noncomputable section
variable {n : ℕ} {k : Fin n → ℤ} {p : Fin 2} {d C : ℝ} {B : Cube n → ℝ}

def bit (i : Fin n) (b : Bool) (B : Cube n → ℝ) (x : Cube n) : ℝ :=
  if x i = b then B x else 0

lemma Mask.bit_mask {D : Cube n → ℝ} {A : Finset (Fin n)} (h : Mask A D) (i : Fin n) (b : Bool) :
    Mask (insert i A) (bit i b D) := by
  constructor
  · intro x y he
    unfold bit
    rw [he i (mem_insert_self _ _), h.dep x y (fun j hj => he j (mem_insert_of_mem hj))]
  · intro x; unfold bit; split
    · exact h.bound _
    · norm_num

lemma E_bit_add (j : ℤ) (i : Fin n) (B : Cube n → ℝ) :
    E k j (bit i true B) + E k j (bit i false B) = E k j B := by
  rw [← E_add]
  exact congrArg (E k j) (funext fun x => by cases h : x i <;> simp [bit, h])

def up (p : Fin 2) (r : ℕ) : ℤ := (p:ℕ) + 2 * (r:ℤ)
def down (p : Fin 2) (r : ℕ) : ℤ := (p:ℕ) - 2 * ((r:ℤ) + 1)

lemma int_level (h : Profile k p d) (x : Cube n) :
    ∃ l : ℤ, lin (kr k) x = l ∧ l % 2 = ((p : ℕ) : ℤ) := by
  obtain ⟨m,hm⟩ := lin_int k x
  refine ⟨(∑ i, k i) + 2*m, ?_, by have := h.par; omega⟩
  unfold kr; rw [hm]; push_cast; ring

lemma count_up (p : Fin 2) (l m : ℤ) (hl : l % 2 = ((p : ℕ) : ℤ)) (hm : 0 ≤ m) :
    ∑ r ∈ range m.toNat, (if l = up p r then (1:ℝ) else 0) =
      if 0 ≤ l ∧ l < 2*m then 1 else 0 := by
  by_cases h : 0 ≤ l ∧ l < 2*m
  · rw [ite_eq_left h, sum_eq_single_of_mem (l/2).toNat (mem_range.mpr (by omega))]
    · rw [ite_eq_left (by unfold up; omega)]
    · intro b _ hb; rw [ite_eq_right (by unfold up; omega)]
  · rw [ite_eq_right h]
    exact sum_eq_zero fun r hr => ite_eq_right (by unfold up; rw [mem_range] at hr; omega)

lemma count_down (p : Fin 2) (l m : ℤ) (hl : l % 2 = ((p : ℕ) : ℤ)) (hm : 0 ≤ m) :
    ∑ r ∈ range m.toNat, (if l = down p r then (1:ℝ) else 0) =
      if -2*m ≤ l ∧ l < 0 then 1 else 0 := by
  by_cases h : -2*m ≤ l ∧ l < 0
  · rw [ite_eq_left h, sum_eq_single_of_mem (-(l/2)-1).toNat (mem_range.mpr (by omega))]
    · rw [ite_eq_left (by unfold down; omega)]
    · intro b _ hb; rw [ite_eq_right (by unfold down; omega)]
  · rw [ite_eq_right h]
    exact sum_eq_zero fun r hr => ite_eq_right (by unfold down; rw [mem_range] at hr; omega)

lemma cross_levels (h : Profile k p d) (i : Fin n) (B : Cube n → ℝ) (x : Cube n) :
    cross k i x * B x = ∑ r ∈ range (k i).toNat,
      (bit i true B x * level k (up p r) x + bit i false B x * level k (down p r) x) := by
  obtain ⟨l, he, hl⟩ := int_level h x
  have hz := zpos h.pos
  have hn := h.nn i
  simp only [cross, Y, coeff, lin_smul, mul_nonneg_iff_of_pos_left hz]
  simp only [lin_fl, he, level, Int.cast_inj, sum_add_distrib,
    ← mul_sum, count_up p l _ hl hn, count_down p l _ hl hn, bit,
    show (0:ℝ) ≤ l ↔ 0 ≤ l by norm_cast]; unfold kr
  cases hx : x i
  · have hf : 0 ≤ (l:ℝ) - 2 * ((k i:ℝ) * sg false) ↔ -2*k i ≤ l := by
      rw [show sg false = -1 from rfl]
      have e : (-2:ℝ)*(k i:ℝ) ≤ l ↔ -2*k i ≤ l := by norm_cast
      rw [← e]; constructor <;> intro <;> linarith
    simp only [hf]; simp only [sg, Bool.false_eq_true, ite_false, ite_true]
    split_ifs <;> grind
  · have hf : 0 ≤ (l:ℝ) - 2 * ((k i:ℝ) * sg true) ↔ 2*k i ≤ l := by
      rw [show sg true = 1 from rfl, mul_one, sub_nonneg]; norm_cast
    simp only [hf]; simp only [sg, Bool.true_eq_false, ite_false, ite_true]
    split_ifs <;> grind

lemma cross_sum (h : Profile k p d) (i : Fin n) (B : Cube n → ℝ) :
    Ex (fun x => cross k i x * B x) / P k = ∑ r ∈ range (k i).toNat,
      (E k (up p r) (bit i true B) + E k (down p r) (bit i false B)) := by
  simp only [cross_levels h i B, Ex_sum, Ex_add, sum_div, add_div, E]

lemma cross_move (h : Profile k p d) (i : Fin n) (hc : 0 ≤ C)
    (hs : ∀ b, Step k (bit i b B) C) :
    |Ex (fun x => cross k i x * B x) / P k - kr k i * E k p.val B| ≤ 2 * kr k i ^ 2 * (C * z k) := by
  have hn := h.nn i
  have hz := zpos h.pos
  have he : ((k i).toNat : ℝ) = kr k i := by rw [← Int.cast_natCast, Int.toNat_of_nonneg hn]; rfl
  have hh (r : ℕ) (hr : r ∈ range (k i).toNat) :
      |(E k (up p r) (bit i true B) + E k (down p r) (bit i false B)) - E k p.val B| ≤
        2 * kr k i * (C * z k) := by
    have h₁ := (hs true).dist p.val r
    have h₂ := (hs false).dist (down p r) (r+1)
    rw [show down p r + 2 * ((r+1:ℕ):ℤ) = p.val by unfold down; omega, abs_sub_comm] at h₂
    have hr' : ((r+1 : ℕ):ℝ) ≤ kr k i := by rw [← he]; exact_mod_cast mem_range.mp hr
    have hl : (r:ℝ) + ((r+1 : ℕ):ℝ) ≤ 2 * kr k i := by push_cast at *; linarith
    rw [← E_bit_add (k := k) p.val i B, add_sub_add_comm]
    refine (abs_add_le _ _).trans ((add_le_add h₁ h₂).trans ?_)
    rw [← add_mul]; gcongr
  rw [cross_sum h, show kr k i * E k p.val B = ∑ _ ∈ range (k i).toNat, E k p.val B by
    rw [sum_const, card_range, nsmul_eq_mul, he], ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hh).trans ?_)
  rw [sum_const, card_range, nsmul_eq_mul, he]; exact le_of_eq (by ring)

lemma jump_move (h : Profile k p d) (hc : 0 ≤ C) (hs : ∀ i b, Step k (bit i b B) C) :
    |Jump k B - E k p.val B| ≤ 2 * C * (z k * √(theta k)) := by
  have hn := zpos h.pos
  have hg := k0_pos
  have hi (i : Fin n) :
      |coeff k i * Ex (fun x => cross k i x * B x) / k0 - coeff k i ^ 2 * E k p.val B| ≤
        2 * C * coeff k i ^ 3 := by
    let T := Ex (fun x => cross k i x * B x)
    have he : coeff k i * T / k0 - coeff k i ^ 2 * E k p.val B =
        coeff k i * z k * (T / P k - kr k i * E k p.val B) := by
      simp only [P, coeff, Pi.smul_apply, smul_eq_mul]; field_simp
    rw [he, abs_mul, abs_of_nonneg (mul_nonneg (coeff_nn h i) hn.le)]
    refine (mul_le_mul_of_nonneg_left (cross_move h i hc (hs i)) (mul_nonneg (coeff_nn h i) hn.le)).trans ?_
    simp only [coeff, Pi.smul_apply, smul_eq_mul]; exact le_of_eq (by ring)
  have he : E k p.val B = ∑ i, coeff k i ^ 2 * E k p.val B := by rw [← sum_mul, coeff_sq h.pos, one_mul]
  rw [Jump, sum_div, he, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => hi i).trans ?_)
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (coeff_cube h) (by positivity)

end
end Halfspace.X
