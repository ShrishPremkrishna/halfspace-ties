import Half.XbMoment

/-! # Changing the level by two by flipping a coordinate of weight one -/

namespace Halfspace.X
open Real Finset
noncomputable section
variable {n : ℕ} {k : Fin n → ℤ} {R u l q : ℝ} {v : Fin n → ℝ}
  {I A : Finset (Fin n)} {B D : Cube n → ℝ} {ψ : ℝ → ℝ}

structure Test (ψ : ℝ → ℝ) (u l q : ℝ) : Prop where
  u0 : 0 ≤ u
  l0 : 0 ≤ l
  q0 : 0 ≤ q
  growth : ∀ y, |ψ y| ≤ u + l * |y| + q * y ^ 2
  secant : ∀ y t, |ψ y - ψ t| ≤ |y - t| * (l + 2 * q * max |y| |t|)

structure Mask (A : Finset (Fin n)) (D : Cube n → ℝ) : Prop where
  dep : DepOn A D
  bound : ∀ x, |D x| ≤ 1

lemma Mask.flip (h : Mask A D) {i : Fin n} (hi : i ∉ A) (x : Cube n) : D (fl i x) = D x :=
  h.dep _ _ fun j hj => by simp [fl, show j ≠ i from fun e => hi (e ▸ hj)]

def signs (I : Finset (Fin n)) (x : Cube n) : ℝ := ∑ i ∈ I, sg (x i)

lemma signs_unit (I : Finset (Fin n)) (h : 0 < (I.card : ℝ)) :
    ∃ w : Fin n → ℝ, dot w w = 1 ∧ ∀ x, signs I x = √I.card * lin w x := by
  let e : Fin n → ℝ := fun i => if i ∈ I then 1 else 0
  have he : dot e e = I.card := by simp [dot, e]
  have hex (x) : lin e x = signs I x := by simp [lin, e, signs]
  refine ⟨(√I.card)⁻¹ • e, ?_, fun x => ?_⟩
  · rw [dot_smul_left, dot_smul_right, ← mul_assoc, ← sq, inv_pow, sq_sqrt h.le, he, inv_mul_cancel₀ h.ne']
  · rw [lin_smul, hex, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]

lemma flip_one (j : ℤ) (B : Cube n → ℝ) {i : Fin n} (hi : k i = 1) :
    E k (j + 2) (fun x => (1 + sg (x i)) * B x) =
      E k j (fun x => (1 - sg (x i)) * B (fl i x)) := by
  rw [E, E, ← Ex_equiv (fl i)]
  congr 1
  refine Ex_congr fun x => ?_
  rw [sg_fl, ite_eq_left rfl, ← sub_eq_add_neg, level, level, lin_fl]
  have he : kr k i = 1 := by simp [kr, hi]
  cases hx : x i
  · have h : lin (kr k) x - 2 * (kr k i * sg false) = ((j + 2 : ℤ) : ℝ) ↔ lin (kr k) x = j := by
      simp only [sg, Bool.false_eq_true, ite_false, he, Int.cast_add, Int.cast_ofNat]
      constructor <;> intro h' <;> linarith
    simp only [h]
  · simp [sg]

def flipSum (I : Finset (Fin n)) (B : Cube n → ℝ) (x : Cube n) : ℝ :=
  ∑ i ∈ I, (1 - sg (x i)) * (B (fl i x) - B x)

lemma flip_id (j : ℤ) (B : Cube n → ℝ) (hi : ∀ i ∈ I, k i = 1) :
    I.card * (E k (j + 2) B - E k j B) =
      E k j (flipSum I B) - E k j (fun x => signs I x * B x) - E k (j + 2) (fun x => signs I x * B x) := by
  have h := sum_congr (s₁ := I) rfl fun i h => flip_one j B (hi i h)
  rw [← E_sum, ← E_sum] at h
  have h₁ (x : Cube n) : ∑ i ∈ I, (1 + sg (x i)) * B x = I.card * B x + signs I x * B x := by
    rw [← sum_mul, sum_add_distrib, add_mul]; simp [signs]
  have h₂ (x : Cube n) : ∑ i ∈ I, (1 - sg (x i)) * B (fl i x) =
      flipSum I B x + (I.card * B x - signs I x * B x) := by
    simp only [flipSum, mul_sub, sum_sub_distrib]
    rw [← sum_mul, sum_sub_distrib, sub_mul]; simp [signs]
  simp only [h₁, h₂, E_add, E_mul, E_sub] at h
  linarith

lemma E_abs_lin (hn : 0 < N k) (hR : 0 ≤ R) (ht : theta k ≤ R ^ 2)
    (j : ℤ) (hv : dot v v ≤ 1) : E k j (fun x => |lin v x|) ≤ 4 * R := by
  have h (y : ℝ) : |y| ≤ 1 / 8 * y ^ 2 + 2 * 1 := by nlinarith [sq_nonneg (|y| - 4), sq_abs y]
  refine (E_mono hn fun x => h (lin v x)).trans ?_
  rw [E_add, E_mul, E_mul]
  linarith [(E_moments hn hR ht j v hv).1, E_one hn hR ht j]

lemma E_weighted (hn : 0 < N k) (hR : 0 ≤ R) (ht : theta k ≤ R ^ 2)
    (j : ℤ) (hv : dot v v ≤ 1) {w : Fin n → ℝ} (hw : dot w w ≤ 1) (hD : Mask A D)
    (hψ : Test ψ u l q) :
    |E k j (fun x => lin w x * (D x * ψ (lin v x)))| ≤ (4 * u + 15 * l + 53 * q) * R := by
  have hu := hψ.u0
  have hl := hψ.l0
  have hq := hψ.q0
  have h (x : Cube n) : |lin w x * (D x * ψ (lin v x))| ≤
      u * |lin w x| + l * (1/2 * lin w x ^ 2 + 1/2 * lin v x ^ 2) +
      q * (2 * lin w x ^ 2 + 1/8 * lin v x ^ 4) := by
    rw [abs_mul, abs_mul]
    refine (mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (abs_nonneg _) (hD.bound x)).trans
      (hψ.growth _)) (abs_nonneg _)).trans ?_
    have h₁ : |lin w x| * |lin v x| ≤ 1/2 * lin w x ^ 2 + 1/2 * lin v x ^ 2 := by
      nlinarith [sq_nonneg (|lin w x| - |lin v x|), sq_abs (lin w x), sq_abs (lin v x)]
    have h₂ : |lin w x| * lin v x ^ 2 ≤ 2 * lin w x ^ 2 + 1/8 * lin v x ^ 4 := by
      nlinarith [sq_nonneg (4 * |lin w x| - lin v x ^ 2), sq_abs (lin w x)]
    linarith [mul_le_mul_of_nonneg_left h₁ hl, mul_le_mul_of_nonneg_left h₂ hq]
  refine (E_abs hn _).trans ((E_mono hn h).trans ?_)
  simp only [E_add, E_mul]
  have hw₂ := (E_moments hn hR ht j w hw).1
  obtain ⟨h₂, h₄⟩ := E_moments hn hR ht j v hv
  have h₁ := E_abs_lin hn hR ht j hw
  linarith [mul_le_mul_of_nonneg_left h₁ hu, mul_le_mul_of_nonneg_left hw₂ hl,
    mul_le_mul_of_nonneg_left h₂ hl, mul_le_mul_of_nonneg_left hw₂ hq, mul_le_mul_of_nonneg_left h₄ hq,
    mul_nonneg hq hR]

lemma sum_abs_le (I : Finset (Fin n)) (hv : dot v v ≤ 1) : ∑ i ∈ I, |v i| ≤ √I.card := by
  apply le_sqrt_of_sq_le
  have h := sum_mul_sq_le_sq_mul_sq I (fun _ => (1 : ℝ)) (fun i => |v i|)
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, sq_abs] at h
  refine h.trans (mul_le_of_le_one_right (by positivity) ?_)
  rw [dot_self_eq] at hv
  exact (sum_le_sum_of_subset_of_nonneg (subset_univ I) (fun _ _ _ => sq_nonneg _)).trans hv

lemma flip_point (hD : Mask A D) (hψ : Test ψ u l q) (hv : dot v v ≤ 1)
    (hi : ∀ i ∈ I, i ∉ A) (x : Cube n) :
    |flipSum I (fun y => D y * ψ (lin v y)) x| ≤
      √I.card * ((4 * l + 16 * q) * 1 + 8 * q * |lin v x|) := by
  have hl := hψ.l0
  have hq := hψ.q0
  have h (i : Fin n) (him : i ∈ I) :
      |(1 - sg (x i)) * (D (fl i x) * ψ (lin v (fl i x)) - D x * ψ (lin v x))| ≤
      |v i| * ((4 * l + 16 * q) * 1 + 8 * q * |lin v x|) := by
    have hs : |1 - sg (x i)| ≤ 2 := by cases x i <;> norm_num [sg]
    have hd : |lin v (fl i x) - lin v x| = 2 * |v i| := by
      rw [lin_fl, sub_right_comm, sub_self, zero_sub, abs_neg, abs_mul, abs_mul, abs_sg, mul_one, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    have hi' : |v i| ≤ 1 := abs_le_of_sq_le_sq ((sq_le_dot v i).trans (by simpa using hv)) (by norm_num)
    have ht : max |lin v (fl i x)| |lin v x| ≤ |lin v x| + 2 := by
      rw [max_le_iff]; constructor
      · linarith [abs_sub_abs_le_abs_sub (lin v (fl i x)) (lin v x)]
      · linarith
    rw [hD.flip (hi i him), ← mul_sub, abs_mul, abs_mul]
    refine (mul_le_mul hs ((mul_le_of_le_one_left (abs_nonneg _) (hD.bound x)).trans
      (hψ.secant _ _)) (by positivity) (by norm_num)).trans ?_
    rw [hd]
    calc _ ≤ 2 * (2 * |v i| * (l + 2 * q * (|lin v x| + 2))) := by gcongr
      _ = _ := by ring
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum h).trans ?_)
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (sum_abs_le I hv) (by positivity)

lemma flip_bound (hn : 0 < N k) (hR : 0 ≤ R) (ht : theta k ≤ R ^ 2)
    (j : ℤ) (hv : dot v v ≤ 1) (hD : Mask A D) (hψ : Test ψ u l q)
    (hi : ∀ i ∈ I, k i = 1) (ha : ∀ i ∈ I, i ∉ A) (hm : 0 < (I.card : ℝ)) :
    |E k (j+2) (fun x => D x * ψ (lin v x)) - E k j (fun x => D x * ψ (lin v x))| ≤
      (8 * u + 34 * l + 154 * q) * R / √I.card := by
  let B := fun x => D x * ψ (lin v x)
  have hl := hψ.l0
  have hq := hψ.q0
  obtain ⟨w, hw, he⟩ := signs_unit I hm
  have h (a : ℤ) : |E k a (fun x => signs I x * B x)| ≤ √I.card * ((4 * u + 15 * l + 53 * q) * R) := by
    simp only [he, mul_assoc, E_mul, abs_mul, abs_of_nonneg (sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_left (E_weighted hn hR ht a hv hw.le hD hψ) (sqrt_nonneg _)
  have h' : |E k j (flipSum I B)| ≤ √I.card * ((4 * l + 48 * q) * R) := by
    refine (E_abs hn _).trans ((E_mono hn (flip_point hD hψ hv ha)).trans ?_)
    simp only [E_mul, E_add]
    apply mul_le_mul_of_nonneg_left _ (sqrt_nonneg _)
    linarith [mul_le_mul_of_nonneg_left (E_one hn hR ht j) (show 0 ≤ 4*l+16*q by positivity),
      mul_le_mul_of_nonneg_left (E_abs_lin hn hR ht j hv) hq]
  change |E k (j+2) B - E k j B| ≤ _
  rw [le_div_iff₀ (sqrt_pos.2 hm)]
  apply le_of_mul_le_mul_left _ (sqrt_pos.2 hm)
  rw [mul_left_comm, mul_self_sqrt hm.le, mul_comm, ← abs_of_pos hm, ← abs_mul, flip_id j B hi]
  refine (abs_sub _ _).trans ((add_le_add ((abs_sub _ _).trans (add_le_add h' (h j))) (h (j+2))).trans ?_)
  rw [abs_of_pos hm]; exact le_of_eq (by ring)

end
end Halfspace.X
