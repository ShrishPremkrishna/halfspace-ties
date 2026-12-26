import Half.XaExcess

/-! # The natural truncation point of the folded integrals -/

namespace Halfspace.X

open Real MeasureTheory Finset Filter
variable {n : ℕ} {k : Fin n → ℤ} {p : Fin 2} {d q : ℝ}

structure Peak (k : Fin n → ℤ) (q : ℝ) : Prop where
  one : 1 ≤ q
  bound : ∀ i, |kr k i| ≤ q
  att : ∃ i, kr k i = q

lemma peak_exists (h : Profile k p d) : ∃ q, Peak k q := by
  have hne : (univ : Finset (Fin n)).Nonempty := by
    by_contra! h0
    have hN := h.pos
    simp [N, h0] at hN
  obtain ⟨j, -, hj⟩ := exists_max_image univ (kr k) hne
  have hi (i) : 0 ≤ kr k i := by unfold kr; exact_mod_cast h.nn i
  have h1 : 1 ≤ kr k j := by
    by_contra! h0
    have hh : k j < 1 := by unfold kr at h0; exact_mod_cast h0
    have he (i) : kr k i = 0 := by
      have h2 : k i ≤ k j := by unfold kr at hj; exact_mod_cast hj i (mem_univ i)
      have := h.nn i
      have h3 : k i = 0 := by omega
      simp [kr, h3]
    have hN := h.pos
    simp [N, he] at hN
  exact ⟨_, h1, fun i => by rw [abs_of_nonneg (hi i)]; exact hj i (mem_univ i), j, rfl⟩

lemma Peak.pos (hq : Peak k q) : 0 < q := by linarith [hq.one]

lemma Peak.end_le (hq : Peak k q) : 1 / q ≤ π / 2 := by
  have : 1 / q ≤ 1 := (div_le_one hq.pos).mpr hq.one
  linarith [pi_gt_three]

lemma Peak.four (hq : Peak k q) : q ^ 4 ≤ ∑ i, kr k i ^ 4 := by
  obtain ⟨i, hi⟩ := hq.att
  rw [← hi]
  exact single_le_sum (f := fun j => kr k j ^ 4) (fun _ _ => by positivity) (mem_univ i)

lemma Peak.gap (hq : Peak k q) (h : Profile k p d) {u : ℝ} (hu : u ∈ Set.Ioc (1 / q) (π / 2)) :
    9.5 ≤ D (kr k) u := by
  obtain ⟨i, hi⟩ := hq.att
  have h0 := hq.pos
  refine h.gap u ⟨(by positivity : 0 ≤ 1 / q).trans hu.1.le, hu.2⟩ ⟨i, ?_⟩
  rw [hi]
  exact (div_le_iff₀ h0).mp hu.1.le

lemma Peak.scaled (hq : Peak k q) (h : Profile k p d) : z k * q ≤ d := by
  obtain ⟨i, hi⟩ := hq.att
  rw [← hi]
  exact h.bound i

lemma Peak.ratio (hq : Peak k q) (h : Profile k p d) : q ^ 2 / N k ≤ 0.00014 ^ 2 := by
  have hp := h.pos
  have h0 := hq.pos
  have ht := (hq.scaled h).trans h.d_le
  rw [z] at ht
  have hu := pow_le_pow_left₀ (by positivity) ht 2
  rwa [mul_pow, div_pow, sq_sqrt hp.le, one_pow, one_div, inv_mul_eq_div] at hu

lemma profile_inv (h : Profile k p d) : 1 / N k ≤ 4 / 10 ^ 16 := by
  have hp := h.pos
  have hh := h.small
  unfold z at hh
  have h2 := pow_le_pow_left₀ (by positivity) hh 2
  rw [div_pow, sq_sqrt hp.le, one_pow] at h2
  linarith

lemma profile_four (h : Profile k p d) : (∑ i, kr k i ^ 4) ≤ 10 * N k :=
  (div_le_iff₀ h.pos).mp h.fourth

lemma profile_theta (h : Profile k p d) : 0 < theta k := by
  obtain ⟨q, hq⟩ := peak_exists h
  have hq0 := hq.pos
  exact div_pos ((by positivity : 0 < q ^ 4).trans_le hq.four) h.pos

lemma peak_tail (hq : Peak k q) (h : Profile k p d) :
    √(N k) * (∫ u in Set.Ioc (1 / q) (π / 2), exp (-(1 / 8) * D (kr k) u ^ 2) / u ^ 2) ≤ 160 := by
  have hp := h.pos
  have hs := sqrt_pos.mpr hp
  have hz : 0 < z k := by unfold z; positivity
  have hq0 := hq.pos
  have ha : ∑ i, (z k • kr k) i ^ 2 = 1 := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← mul_sum]
    change z k ^ 2 * N k = 1
    rw [z, div_pow, sq_sqrt hp.le]; field_simp
  have hd (i) : |(z k • kr k) i| ≤ z k * q := by
    rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hz]
    exact mul_le_mul_of_nonneg_left (hq.bound i) hz.le
  have h4 : (z k * q) ^ 4 ≤ ∑ i, (z k • kr k) i ^ 4 := by
    obtain ⟨i, hi⟩ := hq.att
    rw [← hi]
    exact single_le_sum (f := fun j => (z k • kr k) j ^ 4) (fun _ _ => by positivity) (mem_univ i)
  have h2 : ∑ i, (z k • kr k) i ^ 4 ≤ (z k * q) ^ 2 := by
    obtain ⟨A, -, -, ⟨i, hi⟩, -, hh⟩ := exists_max _ ha
    rw [← hi] at hh
    exact hh.trans (pow_le_pow_left₀ (abs_nonneg _) (hd i) 2)
  have h1 := tail_eighth _ ha (by positivity) hd (by linarith [hq.scaled h, h.d_le]) h4 h2
  have ht := integral_comp_mul_right_Ioi (fun u => exp (-(1 / 8) * D (kr k) u ^ 2) / u ^ 2)
    (1 / (z k * q)) hz
  rw [show 1 / (z k * q) * z k = 1 / q by field_simp, smul_eq_mul] at ht
  have he (u : ℝ) : exp (-(1 / 8) * D (z k • kr k) u ^ 2) / u ^ 2 =
      z k ^ 2 * (exp (-(1 / 8) * D (kr k) (u * z k) ^ 2) / (u * z k) ^ 2) := by
    rw [D_smul, mul_pow]
    by_cases hu : u = 0
    · simp [hu]
    · field_simp
  simp only [he] at h1
  rw [integral_const_mul, ht] at h1
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← mul_sum] at h1
  have hii := tail_integrable (kr k) (show (0 : ℝ) ≤ 1 / 8 by norm_num) (show 0 < 1 / q by positivity)
  have hm := setIntegral_mono_set hii (Eventually.of_forall fun u => by positivity)
    (Eventually.of_forall (show Set.Ioc (1 / q) (π / 2) ⊆ Set.Ioi (1 / q) from Set.Ioc_subset_Ioi_self))
  refine (mul_le_mul_of_nonneg_left hm hs.le).trans ?_
  have hf := profile_four h
  set I := ∫ u in Set.Ioi (1 / q), exp (-(1 / 8) * D (kr k) u ^ 2) / u ^ 2
  change z k ^ 2 * ((z k)⁻¹ * I) ≤ 16 * (z k ^ 4 * ∑ i, kr k i ^ 4) at h1
  rw [z] at h1
  field_simp at h1
  apply le_of_mul_le_mul_right _ hp
  rw [← sq_sqrt hp.le] at hf
  change √(N k) * I * N k ≤ 160 * N k
  linear_combination h1 + 16 * hf + (√(N k) * I - 160) * (-(sq_sqrt hp.le))

end Halfspace.X
