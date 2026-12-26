import Half.Cube
import Half.Normal

/-! # Szarek's inequality with stability -/

namespace Halfspace

open Real Finset

variable {n : ℕ}

theorem third_moment (v : Fin n → ℝ) (h : dot v v = 1) : Ex (fun x => |lin v x| ^ 3) ≤ 2 * Ex (fun x => |lin v x|) := by
  have h1 : ∀ x, ∑ i, (|lin v x| - |lin v (fl i x)|) ≤ 2 * |lin v x| := fun x => by
    have : ∀ i, |lin v x| - |lin v (fl i x)| ≤ 2 * (Real.sign (lin v x) * (v i * sg (x i))) := fun i => by
      rw [lin_fl]
      rcases lt_trichotomy (lin v x) 0 with h | h | h
      · rw [Real.sign_of_neg h, abs_of_neg h]; linarith [neg_abs_le (lin v x - 2 * (v i * sg (x i)))]
      · simp [h]; positivity
      · rw [Real.sign_of_pos h, abs_of_pos h]; linarith [le_abs_self (lin v x - 2 * (v i * sg (x i)))]
    refine (sum_le_sum fun i _ => this i).trans (le_of_eq ?_)
    rw [← mul_sum, ← mul_sum]
    change 2 * (Real.sign (lin v x) * lin v x) = _
    rcases lt_trichotomy (lin v x) 0 with h | h | h
    · rw [Real.sign_of_neg h, abs_of_neg h]; ring
    · simp [h]
    · rw [Real.sign_of_pos h, abs_of_pos h]; ring
  have h2 : Ex (fun x => lin v x ^ 2 * ∑ i, (|lin v x| - |lin v (fl i x)|)) ≤ 2 * Ex fun x => |lin v x| ^ 3 := by
    rw [← Ex_mul_left]
    refine Ex_mono fun x => (mul_le_mul_of_nonneg_left (h1 x) (sq_nonneg _)).trans (le_of_eq ?_)
    rw [← sq_abs]; ring
  have h3 : Ex (fun x => lin v x ^ 2 * ∑ i, (|lin v x| - |lin v (fl i x)|)) = 4 * Ex (fun x => |lin v x| ^ 3) - 4 * Ex fun x => |lin v x| := by
    simp only [mul_sum, Ex_sum]
    have h4 : ∀ i, Ex (fun x => lin v x ^ 2 * (|lin v x| - |lin v (fl i x)|)) = Ex fun x => |lin v x| * (lin v x ^ 2 - lin v (fl i x) ^ 2) := fun i => by
      have h5 := Ex_equiv (fl i) fun x => lin v (fl i x) ^ 2 * |lin v x|
      have h6 : ∀ x, fl i (fl i x) = x := (fl i).left_inv
      simp only [h6] at h5
      simp only [mul_sub, Ex_sub, h5]
      congr 1 <;> exact Ex_congr fun x => mul_comm _ _
    rw [sum_congr rfl fun i _ => h4 i, ← Ex_sum, ← Ex_mul_left, ← Ex_mul_left, ← Ex_sub]
    refine Ex_congr fun x => ?_
    rw [← mul_sum]
    have h5 : ∑ i, (lin v x ^ 2 - lin v (fl i x) ^ 2) = 4 * lin v x ^ 2 - 4 := by
      have h6 : ∀ i, lin v x ^ 2 - lin v (fl i x) ^ 2 = 4 * lin v x * (v i * sg (x i)) - 4 * (v i * v i) := fun i => by
        rw [lin_fl]; have := sg_mul_self (x i); linear_combination (-4 * v i ^ 2) * this
      rw [sum_congr rfl fun i _ => h6 i, sum_sub_distrib, ← mul_sum, ← mul_sum]
      change 4 * lin v x * lin v x - 4 * dot v v = _
      rw [h]; ring
    rw [h5, ← sq_abs]; ring
  linarith

/-- `E |S| (|S| - √2)² ≤ 4 (E |S| - 1 / √2)`. -/
theorem szarek_excess (v : Fin n → ℝ) (h : dot v v = 1) :
    Ex (fun x => |lin v x| * (|lin v x| - √2) ^ 2) ≤ 4 * (Ex (fun x => |lin v x|) - 1 / √2) := by
  have h2 : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  have e : ∀ x, |lin v x| * (|lin v x| - √2) ^ 2 = |lin v x| ^ 3 - 2 * √2 * lin v x ^ 2 + 2 * |lin v x| := fun x => by
    rw [← sq_abs (lin v x)]; linear_combination |lin v x| * h2
  rw [Ex_congr e, Ex_add, Ex_sub, Ex_mul_left, Ex_mul_left, Ex_sq, h]
  have h3 : 4 * (1 / √2) = 2 * √2 := by field_simp; linarith
  linarith [third_moment v h]

theorem szarek (v : Fin n → ℝ) : √(dot v v) / √2 ≤ Ex (fun x => |lin v x|) := by
  rcases (dot_self_nonneg v).eq_or_lt with h | h
  · rw [← h, sqrt_zero, zero_div]; exact Ex_nonneg fun x => abs_nonneg _
  have r0 : 0 < √(dot v v) := sqrt_pos.2 h
  have h1 : dot ((√(dot v v))⁻¹ • v) ((√(dot v v))⁻¹ • v) = 1 := by
    rw [dot_smul_left, dot_smul_right, ← mul_assoc, ← sq, inv_pow, sq_sqrt h.le, inv_mul_cancel₀ h.ne']
  have h2 := (Ex_nonneg fun x => by positivity).trans (szarek_excess _ h1)
  simp only [lin_smul, abs_mul, abs_inv, abs_of_pos r0, Ex_mul_left] at h2
  have h3 : 1 / √2 ≤ (√(dot v v))⁻¹ * Ex fun x => |lin v x| := by linarith
  calc _ = √(dot v v) * (1 / √2) := by ring
    _ ≤ √(dot v v) * ((√(dot v v))⁻¹ * Ex fun x => |lin v x|) := mul_le_mul_of_nonneg_left h3 r0.le
    _ = _ := by field_simp

theorem abs_le_first (v : Fin n → ℝ) (i : Fin n) : |v i| ≤ Ex fun x => |lin v x| := by
  have h1 : Ex (fun x => sg (x i) * lin v x) = v i := by
    have h2 : ∀ x : Cube n, sg (x i) = lin (Pi.single i 1) x := fun x => by simp [lin, Pi.single_apply]
    simp only [h2, Ex_lin_mul]; simp [dot, Pi.single_apply]
  rw [← h1]
  refine (abs_Ex_le _).trans (le_of_eq (Ex_congr fun x => ?_))
  rw [abs_mul, abs_sg, one_mul]

theorem szarek_stable : ∀ η > 0, ∃ c > 0, ∀ (n : ℕ) (v : Fin n → ℝ), dot v v = 1 → Ex (fun x => |lin v x|) ≤ 1 / √2 + c →
    ∃ i j, i ≠ j ∧ |v i ^ 2 - 1 / 2| ≤ η ∧ |v j ^ 2 - 1 / 2| ≤ η := by
  intro η hη
  set d := min η 1 / 8 with hd
  have d0 : 0 < d := by positivity
  have d1 : d ≤ 1 / 8 := by rw [hd]; linarith [min_le_right η 1]
  have d2 : 8 * d ≤ η := by rw [hd]; linarith [min_le_left η 1]
  refine ⟨d ^ 2 / 26, by positivity, fun n v hv hm => ?_⟩
  set m := Ex (fun x => |lin v x|) with hmd
  set q := ∑ i, v i ^ 4 with hq
  have s2 : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  have h1 : (2 * q - 1) ^ 2 ≤ 4 * d ^ 2 := by
    have h2 := Ex_cs (fun x => √|lin v x| * (|lin v x| - √2)) fun x => √|lin v x| * (|lin v x| * (|lin v x| + √2))
    have e1 : ∀ x, √|lin v x| * (|lin v x| - √2) * (√|lin v x| * (|lin v x| * (|lin v x| + √2))) = lin v x ^ 4 - 2 * lin v x ^ 2 := fun x => by
      have h3 := mul_self_sqrt (abs_nonneg (lin v x))
      have h4 := sq_abs (lin v x)
      calc _ = (√|lin v x| * √|lin v x|) * (|lin v x| * (|lin v x| ^ 2 - √2 ^ 2)) := by ring
        _ = |lin v x| ^ 2 * (|lin v x| ^ 2 - 2) := by rw [h3, s2]; ring
        _ = _ := by rw [h4]; ring
    have e2 : ∀ x, (√|lin v x| * (|lin v x| - √2)) ^ 2 = |lin v x| * (|lin v x| - √2) ^ 2 := fun x => by
      rw [mul_pow, sq_sqrt (abs_nonneg _)]
    have e3 : ∀ x, (√|lin v x| * (|lin v x| * (|lin v x| + √2))) ^ 2 ≤ lin v x ^ 6 + 3 * lin v x ^ 4 + 2 * lin v x ^ 2 := fun x => by
      rw [mul_pow, sq_sqrt (abs_nonneg _)]
      have h4 := sq_abs (lin v x)
      have h6 : lin v x ^ 6 = |lin v x| ^ 6 := by rw [show 6 = 2 * 3 from rfl, pow_mul, pow_mul, h4]
      have h5 : lin v x ^ 4 = |lin v x| ^ 4 := by rw [show 4 = 2 * 2 from rfl, pow_mul, pow_mul, h4]
      rw [h6, h5, ← h4]
      set y := |lin v x|
      have y0 : 0 ≤ y := abs_nonneg _
      have h7 : (y + √2) ^ 2 ≤ 2 * (y ^ 2 + 2) := by nlinarith [sq_nonneg (y - √2)]
      have h8 : y ^ 3 * (y + √2) ^ 2 ≤ y ^ 3 * (2 * (y ^ 2 + 2)) := mul_le_mul_of_nonneg_left h7 (by positivity)
      nlinarith [sq_nonneg (y ^ 3 - y ^ 2), sq_nonneg (y ^ 2 - y)]
    rw [Ex_congr e1, Ex_congr e2, Ex_sub, Ex_mul_left, Ex_four, Ex_sq, hv] at h2
    have h3 : Ex (fun x => (√|lin v x| * (|lin v x| * (|lin v x| + √2))) ^ 2) ≤ 26 := by
      refine (Ex_mono e3).trans ?_
      rw [Ex_add, Ex_add, Ex_mul_left, Ex_mul_left, Ex_four, Ex_sq, hv]
      have := Ex_six_le v
      rw [hv] at this
      have q0 : 0 ≤ q := sum_nonneg fun i _ => by positivity
      linarith
    have h4 : Ex (fun x => |lin v x| * (|lin v x| - √2) ^ 2) ≤ 4 * (d ^ 2 / 26) := (szarek_excess v hv).trans (by linarith)
    have h5 := h2.trans (mul_le_mul h4 h3 (Ex_nonneg fun x => sq_nonneg _) (by positivity))
    calc _ = (3 * 1 ^ 2 - 2 * ∑ i, v i ^ 4 - 2 * 1) ^ 2 := by rw [← hq]; ring
      _ ≤ _ := h5
      _ = _ := by ring
  obtain ⟨q1, q2⟩ := abs_le.1 (abs_le_of_sq_le_sq (show (2 * q - 1) ^ 2 ≤ (2 * d) ^ 2 by linarith [h1, mul_pow 2 d 2]) (by linarith))
  have hv' : ∑ i, v i ^ 2 = 1 := by rw [← dot_self_eq, hv]
  -- the largest entry
  have ne : (univ : Finset (Fin n)).Nonempty := by
    by_contra h; rw [not_nonempty_iff_eq_empty] at h; rw [h, sum_empty] at hv'; norm_num at hv'
  obtain ⟨i, -, hi⟩ := exists_max_image univ (fun i => v i ^ 2) ne
  set A := v i ^ 2 with hA
  have A0 : 0 ≤ A := sq_nonneg _
  have a1 : q ≤ A := by
    calc _ ≤ ∑ j, A * v j ^ 2 := sum_le_sum fun j _ => by
          have := mul_le_mul_of_nonneg_right (hi j (mem_univ j)) (sq_nonneg (v j)); nlinarith
      _ = A := by rw [← mul_sum, hv', mul_one]
  have r2 : (1 / √2) ^ 2 = 1 / 2 := by rw [div_pow, s2]; norm_num
  have r1 : 0 < 1 / √2 := by positivity
  have r3 : 1 / √2 ≤ 1 := by nlinarith
  have a2 : A ≤ 1 / 2 + d := by
    have h3 := pow_le_pow_left₀ (abs_nonneg _) ((abs_le_first v i).trans hm) 2
    rw [sq_abs] at h3
    have h4 : d ^ 2 / 26 ≤ d / 26 := by nlinarith
    have h5 : 0 ≤ d ^ 2 / 26 := by positivity
    nlinarith
  -- the second one
  have hsum : A + ∑ j ∈ univ.erase i, v j ^ 2 = 1 := by rw [← hv']; exact add_sum_erase univ (fun j => v j ^ 2) (mem_univ i)
  have hsum4 : A ^ 2 + ∑ j ∈ univ.erase i, v j ^ 4 = q := by
    rw [hq, ← add_sum_erase univ (fun j => v j ^ 4) (mem_univ i), hA]; ring
  have ne2 : (univ.erase i).Nonempty := by
    by_contra h; rw [not_nonempty_iff_eq_empty] at h; rw [h, sum_empty] at hsum; linarith
  obtain ⟨j, hj, hj'⟩ := exists_max_image (univ.erase i) (fun i => v i ^ 2) ne2
  set B := v j ^ 2 with hB
  have B0 : 0 ≤ B := sq_nonneg _
  have b1 : q - A ^ 2 ≤ B * (1 - A) := by
    have : ∑ l ∈ univ.erase i, v l ^ 4 ≤ ∑ l ∈ univ.erase i, B * v l ^ 2 := sum_le_sum fun l hl => by
      have := mul_le_mul_of_nonneg_right (hj' l hl) (sq_nonneg (v l)); nlinarith
    rw [← mul_sum] at this
    have e : ∑ l ∈ univ.erase i, v l ^ 2 = 1 - A := by linarith
    rw [e] at this; linarith
  have b2 : B ≤ 1 - A := by
    have := single_le_sum (f := fun l => v l ^ 2) (fun l _ => sq_nonneg _) hj
    linarith
  refine ⟨i, j, (ne_of_mem_erase hj).symm, abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨?_, by linarith⟩⟩
  have b3 : 1 / 4 - 2 * d - d ^ 2 ≤ B * (1 / 2 + d) := by
    have h3 : B * (1 - A) ≤ B * (1 / 2 + d) := mul_le_mul_of_nonneg_left (by linarith) B0
    nlinarith
  by_contra hc
  push Not at hc
  have hc' : B < 1 / 2 - 8 * d := by linarith
  nlinarith

/-- `y ↦ |y|` lies above this polynomial of degree four. -/
theorem abs_ge_poly (y : ℝ) : 3 / 5 * y ^ 2 - 4 / 125 * y ^ 4 ≤ |y| := by
  have e : y ^ 4 = |y| ^ 4 := by rw [show 4 = 2 * 2 from rfl, pow_mul, pow_mul, sq_abs]
  rw [e, ← sq_abs]
  have y0 := abs_nonneg y
  have : 0 ≤ |y| * (|y| - 5 / 2) ^ 2 * (|y| + 5) := by positivity
  nlinarith

theorem prod_sg_abs (A : Finset (Fin n)) (x : Cube n) : (∏ i ∈ A, sg (x i)) = 1 ∨ (∏ i ∈ A, sg (x i)) = -1 := by
  have : |∏ i ∈ A, sg (x i)| = 1 := by rw [abs_prod]; exact prod_eq_one fun i _ => abs_sg _
  exact eq_or_eq_neg_of_abs_eq this

theorem prod_sg_fl {A : Finset (Fin n)} {l : Fin n} (hl : l ∈ A) (x : Cube n) : ∏ i ∈ A, sg (fl l x i) = -∏ i ∈ A, sg (x i) := by
  rw [← mul_prod_erase A _ hl, ← mul_prod_erase A (fun i => sg (x i)) hl, sg_fl, ite_eq_left rfl, neg_mul]
  congr 2; exact prod_congr rfl fun i hi => by rw [sg_fl, ite_eq_right (ne_of_mem_erase hi)]

/-- The square of a linear form is orthogonal to a product of four or more signs. -/
theorem Ex_sq_prod (A : Finset (Fin n)) (hA : 4 ≤ #A) (v : Fin n → ℝ) : Ex (fun x => lin v x ^ 2 * ∏ i ∈ A, sg (x i)) = 0 := by
  have e : ∀ x, lin v x ^ 2 * ∏ i ∈ A, sg (x i) = ∑ i, ∑ j, v i * v j * (sg (x i) * sg (x j) * ∏ l ∈ A, sg (x l)) := fun x => by
    rw [lin, sq, sum_mul_sum, sum_mul]; refine sum_congr rfl fun i _ => ?_
    rw [sum_mul]; exact sum_congr rfl fun j _ => by ring
  rw [Ex_congr e, Ex_sum]
  refine sum_eq_zero fun i _ => ?_
  rw [Ex_sum]
  refine sum_eq_zero fun j _ => ?_
  rw [Ex_mul_left]
  obtain ⟨l, hl, hl'⟩ : ∃ l ∈ A, l ∉ ({i, j} : Finset (Fin n)) := by
    by_contra hc
    push Not at hc
    have := (card_le_card (show A ⊆ {i, j} from hc)).trans card_le_two
    omega
  simp only [mem_insert, mem_singleton, not_or] at hl'
  have h := Ex_equiv (fl l) fun x => sg (x i) * sg (x j) * ∏ l ∈ A, sg (x l)
  simp only [prod_sg_fl hl] at h
  have h2 : ∀ x : Cube n, sg (fl l x i) * sg (fl l x j) * -∏ l ∈ A, sg (x l) = -(sg (x i) * sg (x j) * ∏ l ∈ A, sg (x l)) := fun x => by
    rw [sg_fl, sg_fl, ite_eq_right (Ne.symm hl'.1), ite_eq_right (Ne.symm hl'.2)]; ring
  rw [Ex_congr h2, Ex_neg] at h
  rw [show Ex (fun x : Cube n => sg (x i) * sg (x j) * ∏ l ∈ A, sg (x l)) = 0 by linarith, mul_zero]

/-- Given the product of the signs on `A`. -/
theorem cond_lower (A : Finset (Fin n)) (hA : 4 ≤ A.card) (ν : ℝ) (hν : ν = 1 ∨ ν = -1) (v : Fin n → ℝ) (h : dot v v = 1) :
    1 / 5 ≤ Ex (fun x => |lin v x| * (if ∏ i ∈ A, sg (x i) = ν then 1 else 0)) := by
  have e : ∀ x : Cube n, (if ∏ i ∈ A, sg (x i) = ν then (1 : ℝ) else 0) = (1 + ν * ∏ i ∈ A, sg (x i)) / 2 := fun x => by
    rcases prod_sg_abs A x with h | h <;> rcases hν with rfl | rfl <;> rw [h] <;> norm_num
  have h1 : ∀ x : Cube n, 3 / 5 * ((lin v x ^ 2 + ν * (lin v x ^ 2 * ∏ i ∈ A, sg (x i))) / 2) - 4 / 125 * lin v x ^ 4
      ≤ |lin v x| * (if ∏ i ∈ A, sg (x i) = ν then 1 else 0) := fun x => by
    have h2 := abs_ge_poly (lin v x)
    have h3 := e x
    split_ifs at h3 ⊢ with hc
    · have : (lin v x ^ 2 + ν * (lin v x ^ 2 * ∏ i ∈ A, sg (x i))) / 2 = lin v x ^ 2 := by linear_combination -(lin v x ^ 2) * h3
      rw [this]; linarith
    · have : (lin v x ^ 2 + ν * (lin v x ^ 2 * ∏ i ∈ A, sg (x i))) / 2 = 0 := by linear_combination -(lin v x ^ 2) * h3
      rw [this]; nlinarith [sq_nonneg (lin v x ^ 2)]
  refine le_trans ?_ (Ex_mono h1)
  rw [Ex_sub, Ex_mul_left, Ex_mul_left, Ex_div, Ex_add, Ex_mul_left, Ex_sq_prod A hA, Ex_sq, Ex_four, h]
  have : 0 ≤ ∑ i, v i ^ 4 := sum_nonneg fun i _ => by positivity
  linarith

/-- On the event that the two signs of the pair `u` cancel. -/
theorem pair_lower (u : Fin n → ℝ) (hu : IsPair u) (v : Fin n → ℝ) (h : dot v v = 1) (ho : dot v u = 0) :
    1 / (2 * √2) ≤ Ex (fun x => |lin v x| * (if lin u x = 0 then 1 else 0)) := by
  obtain ⟨i, j, s, s', hij, hs, hs', rfl⟩ := hu
  rw [dot_pair] at ho
  set u : Fin n → ℝ := fun l => (if l = i then s else 0) + (if l = j then s' else 0) with hu
  have lu : ∀ x : Cube n, lin u x = s * sg (x i) + s' * sg (x j) := fun x => by
    simp [hu, lin, add_mul, sum_add_distrib]
  have ss : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have ss' : s' * s' = 1 := by rcases hs' with rfl | rfl <;> norm_num
  -- the two coefficients merged at `i`
  set v' : Fin n → ℝ := fun l => v l + ((if l = i then v i else 0) + (if l = j then -v j else 0)) with hv'
  have lv : ∀ x : Cube n, lin v' x = lin v x + (v i * sg (x i) - v j * sg (x j)) := fun x => by
    simp [hv', lin, add_mul, sum_add_distrib]; ring
  have nv : 1 ≤ dot v' v' := by
    have e1 : v' = v + fun l => (if l = i then v i else 0) + (if l = j then -v j else 0) := rfl
    have e2 : v i * v i = v j * v j := by
      have : v i * s = -(v j * s') := by linarith
      calc _ = (v i * s) * (v i * s) := by linear_combination -(v i * v i) * ss
        _ = _ := by rw [this]; linear_combination (v j * v j) * ss'
    rw [e1, dot_add_self, dot_pair, dot_pair, h]
    simp only [ite_eq_right hij, ite_eq_right hij.symm, ite_true]
    nlinarith [mul_self_nonneg (v i)]
  have h1 : Ex (fun x => |lin v x| * (if lin u x = 0 then 1 else 0)) = Ex fun x => |lin v' x| * (if lin u x = 0 then 1 else 0) := by
    refine Ex_congr fun x => ?_
    split_ifs with hx
    · rw [lv]
      rw [lu] at hx
      have h2 : v i * sg (x i) = v j * sg (x j) := by
        calc _ = (v i * s) * (s * sg (x i)) := by linear_combination -(v i * sg (x i)) * ss
          _ = (-(v j * s')) * (-(s' * sg (x j))) := by rw [show v i * s = -(v j * s') by linarith, show s * sg (x i) = -(s' * sg (x j)) by linarith]
          _ = _ := by linear_combination (v j * sg (x j)) * ss'
      rw [h2, sub_self, add_zero]
    · simp
  have h2 : Ex (fun x => |lin v' x| * (if lin u x = 0 then 1 else 0)) = Ex fun x => |lin v' x| * (1 - if lin u x = 0 then 1 else 0) := by
    rw [← Ex_equiv (fl j)]
    refine Ex_congr fun x => ?_
    have h3 : v' j = 0 := by simp [hv', hij.symm]
    have h4 : (if lin u (fl j x) = 0 then (1 : ℝ) else 0) = 1 - if lin u x = 0 then 1 else 0 := by
      rw [lu, lu, sg_fl, sg_fl, ite_eq_right hij, ite_eq_left rfl]
      rcases hs with rfl | rfl <;> rcases hs' with rfl | rfl <;> cases x i <;> cases x j <;> norm_num [sg]
    rw [lin_fl, h3, h4]; simp
  have h3 : Ex (fun x => |lin v' x| * (1 - if lin u x = 0 then 1 else 0)) = Ex (fun x => |lin v' x|) - Ex fun x => |lin v' x| * (if lin u x = 0 then 1 else 0) := by
    simp only [mul_sub, mul_one, Ex_sub]
  have h4 : 1 / √2 ≤ Ex fun x => |lin v' x| := by
    refine le_trans ?_ (szarek v')
    gcongr; exact one_le_sqrt.2 nv
  rw [h1]
  have h5 : 1 / (2 * √2) = 1 / √2 / 2 := by rw [div_div, mul_comm]
  linarith

end Halfspace
