import Half.ZInterface

/-! # Exact cost of moving the crossing levels to the central slice -/

namespace Halfspace.Z
open Real Finset X
noncomputable section
variable {n : ℕ} {k : Fin n → ℤ} {p : Fin 2} {d C : ℝ} {B : Cube n → ℝ}

lemma Base.coeff_nn (h : Base k p d) (i : Fin n) : 0 ≤ coeff k i :=
  mul_nonneg (zpos h.pos).le (kr_nonneg h.nn i)

lemma Base.d_nn (h : Base k p d) : 0 ≤ d := by
  obtain ⟨i, hi⟩ := h.attained
  exact (h.coeff_nn i).trans hi.le

lemma Base.coeff_cube (h : Base k p d) : ∑ i, coeff k i ^ 3 ≤ z k * √(theta k) := by
  have hh := sum_cube_le _ (coeff_sq h.pos)
  simp only [abs_of_nonneg (h.coeff_nn _), ← pow_succ] at hh
  refine hh.trans (le_of_eq ?_)
  have he : ∑ i, coeff k i ^ 4 = z k ^ 2 * theta k := by
    simp only [coeff, Pi.smul_apply, smul_eq_mul, mul_pow, ← mul_sum]
    rw [show z k ^ 4 = z k ^ 2 * z k ^ 2 by ring, mul_assoc]
    congr 1
    rw [z_sq h.pos, theta]; ring
  rw [he, sqrt_mul (sq_nonneg _), sqrt_sq (zpos h.pos).le]

lemma Base.int_level (h : Base k p d) (x : Cube n) :
    ∃ l : ℤ, lin (kr k) x = l ∧ l % 2 = ((p : ℕ) : ℤ) := by
  obtain ⟨m,hm⟩ := lin_int k x
  refine ⟨(∑ i, k i) + 2*m, ?_, by have := h.par; omega⟩
  unfold kr; rw [hm]; push_cast; ring

lemma Base.cross_levels (h : Base k p d) (i : Fin n) (B : Cube n → ℝ) (x : Cube n) :
    cross k i x * B x = ∑ r ∈ range (k i).toNat,
      (bit i true B x * level k (up p r) x + bit i false B x * level k (down p r) x) := by
  obtain ⟨l, he, hl⟩ := h.int_level x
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

lemma Base.cross_sum (h : Base k p d) (i : Fin n) (B : Cube n → ℝ) :
    Ex (fun x => cross k i x * B x) / P k = ∑ r ∈ range (k i).toNat,
      (E k (up p r) (bit i true B) + E k (down p r) (bit i false B)) := by
  simp only [h.cross_levels i B, Ex_sum, Ex_add, sum_div, add_div, E]

/-- The two distances at step r add up to 2r+1. -/
lemma cost_sum (m : ℕ) (c : ℝ) :
    ∑ r ∈ range m, ((r : ℝ) * c + ((r+1 : ℕ) : ℝ) * c) = (m : ℝ)^2 * c := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ, ih, Nat.cast_succ]; ring

lemma Base.cross_move (h : Base k p d) (i : Fin n)
    (hs : ∀ b, Step k (bit i b B) C) :
    |Ex (fun x => cross k i x * B x) / P k - kr k i * E k p.val B| ≤ kr k i ^ 2 * (C * z k) := by
  have hn := h.nn i
  have he : ((k i).toNat : ℝ) = kr k i := by rw [← Int.cast_natCast, Int.toNat_of_nonneg hn]; rfl
  have hh (r : ℕ) :
      |(E k (up p r) (bit i true B) + E k (down p r) (bit i false B)) - E k p.val B| ≤
        (r : ℝ) * (C * z k) + ((r+1 : ℕ) : ℝ) * (C * z k) := by
    have h₁ := (hs true).dist p.val r
    have h₂ := (hs false).dist (down p r) (r+1)
    rw [show down p r + 2 * ((r+1:ℕ):ℤ) = p.val by unfold down; omega, abs_sub_comm] at h₂
    rw [← E_bit_add (k := k) p.val i B, add_sub_add_comm]
    exact (abs_add_le _ _).trans (add_le_add h₁ h₂)
  rw [h.cross_sum, show kr k i * E k p.val B = ∑ _ ∈ range (k i).toNat, E k p.val B by
    rw [sum_const, card_range, nsmul_eq_mul, he], ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun r _ => hh r).trans ?_)
  rw [cost_sum, he]

lemma Base.jump_move (h : Base k p d) (hc : 0 ≤ C) (hs : ∀ i b, Step k (bit i b B) C) :
    |Jump k B - E k p.val B| ≤ C * (z k * √(theta k)) := by
  have hn := zpos h.pos
  have hg := k0_pos
  have hi (i : Fin n) :
      |coeff k i * Ex (fun x => cross k i x * B x) / k0 - coeff k i ^ 2 * E k p.val B| ≤
        C * coeff k i ^ 3 := by
    let T := Ex (fun x => cross k i x * B x)
    have he : coeff k i * T / k0 - coeff k i ^ 2 * E k p.val B =
        coeff k i * z k * (T / P k - kr k i * E k p.val B) := by
      simp only [P, coeff, Pi.smul_apply, smul_eq_mul]; field_simp
    rw [he, abs_mul, abs_of_nonneg (mul_nonneg (h.coeff_nn i) hn.le)]
    refine (mul_le_mul_of_nonneg_left (h.cross_move i (hs i)) (mul_nonneg (h.coeff_nn i) hn.le)).trans ?_
    simp only [coeff, Pi.smul_apply, smul_eq_mul]; exact le_of_eq (by ring)
  have he : E k p.val B = ∑ i, coeff k i ^ 2 * E k p.val B := by rw [← sum_mul, coeff_sq h.pos, one_mul]
  rw [Jump, sum_div, he, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => hi i).trans ?_)
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left h.coeff_cube (by positivity)

variable {v : Fin n → ℝ} {A : Finset (Fin n)} {D : Cube n → ℝ} {ψ : ℝ → ℝ}

lemma Base.jump_test {u l q C R L : ℝ} (h : Base k p d) (hd : Dense k R L) (hv : dot v v ≤ 1)
    (hD : Mask A D) (ha : A.card ≤ 44) (ht : Test ψ u l q)
    (hc : 0 ≤ C) (hc' : (8*u+34*l+154*q)*R*L ≤ C) :
    |Jump k (fun x => D x * ψ (lin v x)) - E k p.val (fun x => D x * ψ (lin v x))| ≤ C*(z k * R) := by
  have hs (i : Fin n) (b : Bool) : Step k (bit i b (fun x => D x * ψ (lin v x))) C := by
    have he : bit i b (fun x => D x * ψ (lin v x)) = fun x => bit i b D x * ψ (lin v x) := by
      funext x; simp only [bit]; split <;> simp
    rw [he]
    exact hd.step (hD.bit_mask i b) ((card_insert_le _ _).trans (by omega)) hv ht hc'
  refine (h.jump_move hc hs).trans ?_
  have hz := zpos h.pos
  have hh := sqrt_le_iff.mpr ⟨hd.rpos,hd.fourth⟩
  gcongr

end
end Halfspace.Z
