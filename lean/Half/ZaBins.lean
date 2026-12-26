import Half.ZaGrid
import Half.ZaSelect

/-! # Locating the first ten peaks and testing adjacent pairs -/

namespace Halfspace.Z
open Finset Real MeasureTheory Filter X
noncomputable section
variable {n : ℕ} {a : Fin n → ℝ} {e : Fin n} {U j t : ℝ}

structure Reference (a : Fin n → ℝ) (e : Fin n) (U : ℝ) : Prop extends Early a e U where
  many : 0.2 * (U / π) ^ 2 ≤ (ones (nearest a U)).card
  tiny : ∀ i, a i ≤ 0.025
  high : 0.997 * π ^ 2 ≤ U ^ 2 * ∑ i, a i ^ 4

lemma Reference.phase (h : Reference a e U) (ht : 0 < residual a t) (ht0 : 0 ≤ t) :
    D (kr (nearest a U)) (π * t / U) ≤ 6.5 + 13 * t / U := by
  have hu := h.pos
  have he : kr (nearest a U) = (U / π) • a + (-1 / π : ℝ) • err a U (nearest a U) := by
    ext i
    simp only [err, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    field_simp; ring
  rw [he]
  refine (D_add_vec _ _ _).trans ?_
  rw [D_smul, show π * t / U * (U / π) = t by field_simp, dot_smul_left, dot_smul_right,
    nearest_sq, ← mul_assoc, sqrt_mul (mul_self_nonneg _), sqrt_mul_self_eq_abs,
    sqrt_sq (zero_le_D _ _), abs_of_nonneg (by positivity : 0 ≤ π * t / U),
    abs_of_neg (by have := pi_pos; exact div_neg_of_neg_of_pos (by norm_num) this : (-1 : ℝ) / π < 0)]
  refine add_le_add (residual_small ht) ?_
  field_simp
  nlinarith [h.hit]

lemma Reference.near (h : Reference a e U) (hj : 1 ≤ j) (hz : ∃ m : ℤ, j = m)
    (ht : t ∈ Set.Ioc ((j - 0.5) * U) ((j + 0.5) * U)) (hp : 0 < residual a t) :
    |t - j * U| ≤ 46 * j := by
  have hu := h.pos
  have ht0 : 0 ≤ t := by nlinarith [ht.1]
  have hh := h.phase hp ht0
  set k := nearest a U
  set u := π * t / U
  have hbound : |u - j * π| ≤ π / 2 := by
    rw [abs_le]
    unfold u
    constructor <;> field_simp <;> linarith [ht.1, ht.2]
  have hm : (ones k).card * (u - j * π) ^ 2 ≤ D (kr k) u ^ 2 := by
    rw [D_sq_eq]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ (ones k))
      fun i _ _ => sq_nonneg (dpi (u * kr k i)))
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun i hi => ?_
    have he : kr k i = 1 := by simp [kr, (mem_filter.mp hi).2]
    rw [he, mul_one]
    obtain ⟨m, heq⟩ := hz
    rw [heq, ← zsmul_eq_mul, ← sq_abs, ← dpi_eq (by rw [zsmul_eq_mul, ← heq]; exact hbound),
      periodic_dpi.sub_zsmul_eq]
  have hlo := (mul_le_mul_of_nonneg_right h.many (sq_nonneg (u - j * π))).trans hm
  rw [mul_assoc, ← mul_pow, show U / π * (u - j * π) = t - j * U by unfold u; field_simp] at hlo
  have h1 : 0.447 * |t - j * U| ≤ D (kr k) u := by
    have h2 : (0.447 * |t - j * U|) ^ 2 ≤ D (kr k) u ^ 2 := by
      rw [mul_pow, sq_abs]; linarith [sq_nonneg (t - j * U)]
    nlinarith [zero_le_D (kr k) u]
  have h3 := le_abs_self (t - j * U)
  have h4 := mul_le_mul_of_nonneg_right h.large (abs_nonneg (t - j * U))
  have h5 := mul_le_mul_of_nonneg_right hj hu.le
  have h6 := h1.trans hh
  rw [← sub_le_iff_le_add', le_div_iff₀ hu] at h6
  have h7 : 46 * j * U < |t - j * U| * U → False := by
    intro hn
    linarith
  exact (mul_le_mul_iff_left₀ hu).mp (le_of_not_gt h7)

def mass (a : Fin n → ℝ) (U q : ℝ) :=
  (∫ t in Set.Ioi (q * U), residual a t) * U ^ 2

lemma mass_diff {q q' : ℝ} (hu : 0 < U) (hq : 0 < q) (hqq : q ≤ q') :
    mass a U q - mass a U q' =
      (∫ t in Set.Ioc (q * U) (q' * U), residual a t) * U ^ 2 := by
  have hq' := hq.trans_le hqq
  have hi := residual_int a (show 0 < q * U by positivity)
  have he := setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
    (hi.mono_set (show Set.Ioc (q * U) (q' * U) ⊆ Set.Ioi (q * U) from Set.Ioc_subset_Ioi_self))
    (residual_int a (show 0 < q' * U by positivity))
  rw [Set.Ioc_union_Ioi_eq_Ioi (by gcongr)] at he
  unfold mass
  rw [he, add_mul, add_sub_cancel_right]

lemma Reference.bin (h : Reference a e U) (hj : 1 ≤ j) (hz : ∃ m : ℤ, j = m)
    {q : ℝ} (hql : j - 0.5 ≤ q) (hqu : q ≤ j + 0.5) :
    ∃ s, |s - j * U| ≤ 46 * j + 7 ∧
      mass a U q - mass a U (j + 0.5) ≤ 2.56 * 1.012 / j ^ 2 * g (gamma a s) := by
  have hu := h.pos
  have hq : 0 < q := by linarith
  have hj0 : 0 < j := by linarith
  rw [mass_diff hu hq hqu]
  set I := Set.Ioc (q * U) ((j + 0.5) * U)
  by_cases hr : ∃ r ∈ I, 0 < residual a r
  · obtain ⟨r, hr, hp⟩ := hr
    have hn (t : ℝ) (ht : t ∈ I) (htp : 0 < residual a t) : |t - j * U| ≤ 46 * j :=
      h.near hj hz ⟨lt_of_le_of_lt (mul_le_mul_of_nonneg_right hql hu.le) ht.1, ht.2⟩ htp
    obtain ⟨s, hs⟩ := h.center hp
    refine ⟨s, by linarith [hs.near, hn _ hr hp, abs_sub_le s r (j * U)], ?_⟩
    have ht0 : 0 < j * (U - 46) := mul_pos hj0 (by linarith [h.large])
    have hi := h.sharp (by positivity : 0 < q * U) (by gcongr : q * U ≤ (j + 0.5) * U)
      (by nlinarith) ht0 (fun t ht htp => by linarith [(abs_le.mp (hn _ ht htp)).1])
      hr hs (by norm_num : (0 : ℝ) < 0.48) (by norm_num) (by norm_num : (0 : ℝ) ≤ 2.56)
      (by linarith [pi_lt_d4]) (by linarith [pow_le_pow_left₀ (h.nn e) (h.tiny e) 2])
    refine (mul_le_mul_of_nonneg_right hi (sq_nonneg U)).trans ?_
    have he : U ^ 2 ≤ 1.012 * (U - 46) ^ 2 := by nlinarith [h.large, sq_nonneg (U - 9400)]
    rw [g]
    have hu' : 0 < U - 46 := by linarith [h.large]
    field_simp
    linarith
  push Not at hr
  refine ⟨j * U, by rw [sub_self, abs_zero]; positivity, ?_⟩
  have hi : ∫ t in I, residual a t ≤ 0 := setIntegral_nonpos measurableSet_Ioc hr
  exact (mul_nonpos_of_nonpos_of_nonneg hi (sq_nonneg U)).trans (by unfold g; positivity)

def Away (a : Fin n → ℝ) (U : ℝ) : Prop :=
  ∀ s, |s - U| ≤ 1000 → 0.82 * π ≤ gamma a s

lemma Reference.pair (h : Reference a e U) (hd : Away a U)
    (hj : 1 ≤ j) (hj' : j ≤ 9) (hz : ∃ m : ℤ, j = m) :
    mass a U (j - 0.5) - mass a U (j + 1.5) ≤ 2.56 * 1.012 / j ^ 2 * 1.07 := by
  obtain ⟨s, hs, h1⟩ := h.bin hj hz le_rfl (by linarith)
  have hz' : ∃ m : ℤ, j + 1 = m := by
    obtain ⟨m, rfl⟩ := hz
    exact ⟨m + 1, by push_cast; ring⟩
  obtain ⟨t, ht, h2⟩ := h.bin (by linarith) hz' (q := j + 0.5) (by linarith) (by linarith)
  have h3 : |t - s - U| ≤ 1000 := by
    rw [abs_le] at hs ht ⊢
    constructor <;> linarith
  have h4 := g_pair (gamma_nn _ _) (gamma_nn _ _) ((hd _ h3).trans (gamma_sub a t s))
  have hj0 : 0 < j := by linarith
  have h5 : 2.56 * 1.012 / (j + 1) ^ 2 * g (gamma a t) ≤
      2.56 * 1.012 / j ^ 2 * g (gamma a t) := by
    unfold g
    gcongr
    linarith
  rw [show j + 1 + 0.5 = j + 1.5 by ring] at h2
  linarith [mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ 2.56 * 1.012 / j ^ 2)]

/-- Either the residual tail is small, or the second peak is close to
an even lattice point. Empty intervals may use their midpoint as center. -/
lemma Reference.second (h : Reference a e U) (hd : Away a U)
    {T : ℝ} (ht : 14 ≤ T) (ht' : T ≤ U) (hbig : ¬ Small a T) :
    ∃ s, |s - 2 * U| ≤ 99 ∧ ∃ k : Fin n → ℤ, (∑ i, k i) % 2 = 0 ∧
      √(dot (err a s k) (err a s k)) ≤ 0.58 * π := by
  have hu := h.pos
  obtain ⟨s, hs, h1⟩ := h.bin (j := 1) le_rfl ⟨1, by norm_num⟩ (q := 1) (by norm_num) (by norm_num)
  obtain ⟨t, ht2, h2⟩ := h.bin (j := 2) (by norm_num) ⟨2, by norm_num⟩ (q := 1.5)
    (by norm_num) (by norm_num)
  refine ⟨t, by linarith, ?_⟩
  by_contra! hn
  have h3 := g_first (hd s (by rw [one_mul] at hs; linarith))
  have h4 := g_second (le_gamma (fun k hk => (hn k hk).le))
  have p3 := h.pair hd (j := 3) (by norm_num) (by norm_num) ⟨3, by norm_num⟩
  have p5 := h.pair hd (j := 5) (by norm_num) (by norm_num) ⟨5, by norm_num⟩
  have p7 := h.pair hd (j := 7) (by norm_num) (by norm_num) ⟨7, by norm_num⟩
  have p9 := h.pair hd (j := 9) (by norm_num) (by norm_num) ⟨9, by norm_num⟩
  norm_num at h1 h2 p3 p5 p7 p9
  apply hbig
  have hsum : mass a U 1 - mass a U 10.5 ≤ 0.76 := by
    norm_num
    linarith only [h1, h2, h3, h4, p3, p5, p7, p9]
  rw [mass_diff hu (by norm_num) (by norm_num), one_mul] at hsum
  exact h.suffices ht ht' (q := 10.5) (B := 0.76) (by norm_num)
    ((le_div_iff₀ (by positivity)).mpr hsum) (by nlinarith [h.high, pi_gt_d4])

end
end Halfspace.Z
