import Half.ZaSelect

/-! # Converting an approximate integer multiple to a transverse perturbation -/

namespace Halfspace.Z
open Real Finset X
noncomputable section
variable {n : ℕ} {a : Fin n → ℝ} {k : Fin n → ℤ} {e : Fin n} {r ρ U : ℝ}

/-- The closest contact on a ray need not be a coordinatewise rounding. -/
structure Contact (a : Fin n → ℝ) (k : Fin n → ℤ) (r ρ : ℝ) : Prop where
  unit : ∑ i, a i ^ 2 = 1
  nn : ∀ i, 0 ≤ k i
  large : 2950 ≤ r
  small : ρ ≤ 0.82
  size : √(dot (r • a - kr k) (r • a - kr k)) ≤ ρ

def Target (a : Fin n → ℝ) : Prop := 2 / π + 1 / 10 ^ 7 * ∑ i, a i ^ 4 ≤ W a

lemma scale_err (a : Fin n → ℝ) (k : Fin n → ℤ) (s : ℝ) :
    √(dot (err a s k) (err a s k)) =
      π * √(dot ((s / π) • a - kr k) ((s / π) • a - kr k)) := by
  have he : err a s k = π • ((s / π) • a - kr k) := by
    rw [smul_sub, smul_smul, mul_div_cancel₀ _ pi_pos.ne', err]
  rw [he, dot_smul_left, dot_smul_right, ← mul_assoc, sqrt_mul (mul_self_nonneg _),
    sqrt_mul_self_eq_abs, abs_of_pos pi_pos]

lemma abs_contact (ha : ∀ i, 0 ≤ a i) (hr : 0 ≤ r)
    (hp : (∑ i, k i) % 2 = 0)
    (hs : √(dot (r • a - kr k) (r • a - kr k)) ≤ ρ) :
    ∃ l : Fin n → ℤ, (∀ i, 0 ≤ l i) ∧ (∑ i, l i) % 2 = 0 ∧
      √(dot (r • a - kr l) (r • a - kr l)) ≤ ρ := by
  refine ⟨fun i => |k i|, fun i => abs_nonneg _, ?_, le_trans (sqrt_le_sqrt ?_) hs⟩
  · have he (A : Finset (Fin n)) : (∑ i ∈ A, |k i|) % 2 = (∑ i ∈ A, k i) % 2 := by
      induction A using Finset.induction_on with
      | empty => simp
      | @insert i s hi ih =>
        rw [sum_insert hi, sum_insert hi, Int.add_emod, Int.add_emod (k i), ih]
        have ht : |k i| % 2 = k i % 2 := by
          rcases abs_choice (k i) with h | h
          · rw [h]
          · rw [h]; omega
        rw [ht]
    exact (he univ).trans hp
  rw [dot_self_eq, dot_self_eq]
  refine sum_le_sum fun i _ => ?_
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, kr, Int.cast_abs]
  have he := abs_abs_sub_abs_le_abs_sub (r * a i) (k i : ℝ)
  rw [abs_of_nonneg (mul_nonneg hr (ha _))] at he
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) he 2

lemma Contact.pos (h : Contact a k r ρ) : 0 < r := by linarith [h.large]

lemma Contact.nnρ (h : Contact a k r ρ) : 0 ≤ ρ := (sqrt_nonneg _).trans h.size

lemma Contact.sq (h : Contact a k r ρ) :
    dot (r • a - kr k) (r • a - kr k) ≤ ρ ^ 2 := (sqrt_le_left h.nnρ).mp h.size

lemma Contact.entry (h : Contact a k r ρ) (i : Fin n) : kr k i ≤ r * a i + ρ := by
  have hi := (sq_le_dot (r • a - kr k) i).trans h.sq
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi
  nlinarith [h.nnρ]

lemma Contact.root (h : Contact a k r ρ) : |√(N k) - r| ≤ ρ := by
  have hu : √(dot (r • a) (r • a)) = r := by
    rw [dot_smul_left, dot_smul_right, dot_self_eq a, h.unit, mul_one, sqrt_mul_self h.pos.le]
  have hk : √(dot (kr k) (kr k)) = √(N k) := by rw [dot_self_eq, N]
  have h1 := sqrt_dot_add_le (kr k) (r • a - kr k)
  rw [add_sub_cancel, hu, hk] at h1
  have h2 := sqrt_dot_add_le (r • a) (kr k - r • a)
  rw [add_sub_cancel, hu, hk, ← neg_sub, show ∀ b : Fin n → ℝ, dot (-b) (-b) = dot b b from
    fun b => by simp [dot]] at h2
  rw [abs_le]
  constructor <;> linarith [h.size]

lemma Contact.norm (h : Contact a k r ρ) : 0.999 * r ^ 2 ≤ N k ∧ N k ≤ 1.001 * r ^ 2 := by
  have hh := abs_le.mp h.root
  have hr := h.large
  have h1 : 0.9996 * r ≤ √(N k) := by linarith [h.small]
  have h2 : √(N k) ≤ 1.0004 * r := by linarith [h.small]
  have hn : 0 ≤ N k := sum_nonneg fun _ _ => sq_nonneg _
  have he := sq_sqrt hn
  constructor
  · linarith [pow_le_pow_left₀ (by linarith) h1 2, sq_nonneg r]
  · linarith [pow_le_pow_left₀ (sqrt_nonneg _) h2 2, sq_nonneg r]

lemma Contact.npos (h : Contact a k r ρ) : 0 < N k :=
  lt_of_lt_of_le (by have := h.pos; positivity) h.norm.1

lemma Contact.zle (h : Contact a k r ρ) : z k ≤ 0.00034 := by
  rw [z, div_le_iff₀ (sqrt_pos.mpr h.npos)]
  linarith [(abs_le.mp h.root).1, h.small, h.large]

lemma Contact.coord (h : Contact a k r ρ) (i : Fin n) (hai : a i ≤ 0.074) :
    z k * kr k i ≤ a i + 0.00031 := by
  have ht : 0 ≤ kr k i := by unfold kr; exact_mod_cast h.nn i
  have h0 : 0 ≤ a i + 0.00031 := by
    apply le_of_mul_le_mul_left _ h.pos
    linarith [h.entry i, h.small, h.large]
  rw [z, one_div, inv_mul_le_iff₀ (sqrt_pos.mpr h.npos)]
  have h1 := mul_le_mul_of_nonneg_right (show r - 0.82 ≤ √(N k) by
    linarith [(abs_le.mp h.root).1, h.small]) h0
  linarith [h.large, h.entry i, h.small]

lemma Contact.maximum (h : Contact a k r ρ) :
    ∃ d, (∀ i, z k * kr k i ≤ d) ∧ ∃ i, z k * kr k i = d := by
  have hne : (univ : Finset (Fin n)).Nonempty := by
    by_contra! h0
    have hh := h.unit
    simp [h0] at hh
  obtain ⟨j, -, hj⟩ := exists_max_image univ (fun i => z k * kr k i) hne
  exact ⟨_, fun i => hj i (mem_univ _), j, rfl⟩

lemma Contact.finish (h : Contact a k r ρ) {R : ℝ} (hR : ρ + 0.001 ≤ R)
    (hf : ∀ x, lin a x ≠ 0) (hb : N k * (∑ i, a i ^ 4) ≤ 16) (hw : Win k R) : Target a := by
  set q := dot (kr k) a
  have he := h.sq
  rw [dot_sub_self, dot_smul_left, dot_smul_right, dot_self_eq a, h.unit,
    dot_smul_left, dot_comm a (kr k), dot_self_eq (kr k)] at he
  change r * (r * 1) - 2 * (r * q) + N k ≤ ρ ^ 2 at he
  have hn := h.npos
  have huv := dot_cs (kr k) a
  rw [dot_self_eq a, h.unit, dot_self_eq (kr k)] at huv
  change q ^ 2 ≤ N k * 1 at huv
  have hd : N k - q ^ 2 ≤ ρ ^ 2 := by linarith [sq_nonneg (r - q)]
  have hq : 2900 < q := by
    have hρ := pow_le_pow_left₀ h.nnρ h.small 2
    nlinarith [h.large, sq_nonneg (r - 2950)]
  have hq0 : 0 < q := by linarith
  set b := (N k / q) • a - kr k
  have hb0 : dot (kr k) b = 0 := by
    rw [dot_sub_right, dot_smul_right, dot_self_eq (kr k)]
    change N k / q * q - N k = 0
    rw [div_mul_cancel₀ _ hq0.ne', sub_self]
  have hsize : √(dot b b) ≤ R := by
    have hR0 : 0 < R := by linarith [h.nnρ]
    rw [sqrt_le_left hR0.le, dot_sub_self, dot_smul_left, dot_smul_right, dot_self_eq a,
      h.unit, dot_smul_left, dot_comm a (kr k), dot_self_eq (kr k)]
    change N k / q * (N k / q * 1) - 2 * (N k / q * q) + N k ≤ R ^ 2
    have h1 : N k ≤ 1.001 * q ^ 2 := by nlinarith [pow_le_pow_left₀ h.nnρ h.small 2]
    have h2 : 1.001 * ρ ^ 2 ≤ R ^ 2 := by
      nlinarith [h.nnρ, h.small, pow_le_pow_left₀ (by linarith [h.nnρ]) hR 2]
    have h3 := mul_le_mul_of_nonneg_left hd hn.le
    have h4 := mul_le_mul_of_nonneg_right h1 (sq_nonneg ρ)
    have h5 := mul_le_mul_of_nonneg_right h2 (sq_nonneg q)
    field_simp
    linarith
  have eq : kr k + b = (N k / q) • a := add_sub_cancel _ _
  have hpos : 0 < N k / q := by positivity
  have hg := hw b hb0 hsize (fun x => by rw [eq, lin_smul]; exact mul_ne_zero hpos.ne' (hf x))
  rw [eq, W_smul _ hpos] at hg
  have hk := k0_pos
  have h1 := mul_le_mul_of_nonneg_right hg (sq_nonneg k0)
  rw [mul_assoc, sub_mul, div_mul_cancel₀ _ (by positivity), one_mul] at h1
  rw [Target, ← k0_sq]
  apply le_of_mul_le_mul_left _ hn
  linarith [pow_le_pow_left₀ (by norm_num) k0_lower 2]

end
end Halfspace.Z
