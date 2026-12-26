import Half.HeadTail
import Half.HeadGain
import Half.Threshold

/-! # Halfspaces with a regular part and any number of large coefficients -/

namespace Halfspace

open Real Finset MeasureTheory

variable {n : ℕ}

/-! ### The weight and the first moment -/

/-- Cauchy and Schwarz; `f` may take any values on ties. -/
lemma weight_ge (a : Fin n → ℝ) (s : ℝ) (f : Cube n → ℝ) (hf : ∀ x, f x * (lin a x - s) = |lin a x + -s|) :
    (Ex fun x => |lin a x + -s|) ^ 2 ≤ (s ^ 2 + ∑ i, a i ^ 2) * ((Ex f) ^ 2 + ∑ i, (Ex fun x => f x * sg (x i)) ^ 2) := by
  have h1 : (Ex fun x => |lin a x + -s|) = ∑ i : Option (Fin n), (i.elim (-s) a : ℝ) * (i.elim (Ex f) fun i => Ex fun x => f x * sg (x i) : ℝ) := by
    rw [Fintype.sum_option]
    simp only [Option.elim]
    have h := Ex_mul_lin f a
    rw [dot] at h
    rw [← h, ← Ex_mul_left, ← Ex_add]
    refine Ex_congr fun x => ?_
    rw [← hf]; ring
  have h2 := sum_mul_sq_le_sq_mul_sq univ (fun i : Option (Fin n) => (i.elim (-s) a : ℝ)) fun i => (i.elim (Ex f) fun i => Ex fun x => f x * sg (x i) : ℝ)
  rw [← h1, Fintype.sum_option, Fintype.sum_option] at h2
  simpa only [Option.elim, neg_sq] using h2

/-- The first moment is at least every coefficient. -/
lemma moment_ge (a : Fin n → ℝ) (s : ℝ) (i : Option (Fin n)) : |(i.elim (-s) a : ℝ)| ≤ Ex fun x => |lin a x + -s| := by
  have h0 : ∀ e : Fin n → ℝ, Ex (fun x => lin e x) = 0 := fun e => by
    have h := Ex_equiv neg fun x => lin e x
    simp only [lin_neg, Ex_neg] at h
    linarith
  rcases i with - | i
  · refine le_trans (le_of_eq ?_) (abs_Ex_le _)
    rw [Ex_add, h0, Ex_const, zero_add]; rfl
  · have h1 : ∀ x : Cube n, |lin a x + -s| = |(lin a x + -s) * sg (x i)| := fun x => by rw [abs_mul, abs_sg, mul_one]
    rw [Ex_congr h1]
    refine le_trans (le_of_eq ?_) (abs_Ex_le _)
    have h2 : ∀ x : Cube n, sg (x i) = lin (Pi.single i 1) x := fun x => by
      simp [lin, Pi.single_apply]
    have h3 : Ex (fun x => (lin a x + -s) * sg (x i)) = a i := by
      simp only [h2, add_mul]
      rw [Ex_add, Ex_lin_mul, Ex_mul_left, h0]
      simp [dot, Pi.single_apply]
    rw [h3]; rfl

/-- The first moment as an integral over the whole list. -/
lemma moment_list (a : Fin n → ℝ) (s : ℝ) :
    IntegrableOn (fun t => (1 - ∏ i : Option (Fin n), cos (t * i.elim (-s) a)) / t ^ 2) (Set.Ioi 0) ∧
      Ex (fun x => |lin a x + -s|) = (2 / π) * ∫ t in Set.Ioi 0, (1 - ∏ i : Option (Fin n), cos (t * i.elim (-s) a)) / t ^ 2 := by
  simp only [Fintype.prod_option, Option.elim]
  exact ⟨moment_integrable a (-s), moment_eq a (-s)⟩

/-! ### The regular part replaced by a normal variable -/

theorem list_moment {ι : Type*} [Fintype ι] [DecidableEq ι] (T : Finset ι) (v : ι → ℝ) (hT : ∑ i ∈ T, v i ^ 2 = 1) (h2 : ∀ i ∉ T, |v i| ≤ 2)
    (h3 : ∀ i ∉ T, 1.57 * v i ^ 2 ≤ ∑ i, v i ^ 2) (hi : IntegrableOn (fun t => (1 - ∏ i, cos (t * v i)) / t ^ 2) (Set.Ioi 0)) :
    k0 * √(∑ i, v i ^ 2) * (1 + 0.00008 * ∑ i ∈ Tᶜ, v i ^ 4 / (∑ i, v i ^ 2) ^ 2) - 8 * ∑ i ∈ T, v i ^ 4 ≤
      (2 / π) * ∫ t in Set.Ioi 0, (1 - ∏ i, cos (t * v i)) / t ^ 2 := by
  obtain ⟨t1, t2⟩ := tail_transfer' T v hT
  have hpt : ∀ t, |(1 - exp (-t ^ 2 / 2) * ∏ i ∈ Tᶜ, cos (t * v i)) / t ^ 2 - (1 - ∏ i, cos (t * v i)) / t ^ 2| ≤ |exp (-t ^ 2 / 2) - ∏ i ∈ T, cos (t * v i)| / t ^ 2 := fun t => by
    rw [← prod_mul_prod_compl T, ← sub_div, abs_div, abs_of_nonneg (sq_nonneg t)]
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg t)
    rw [show 1 - exp (-t ^ 2 / 2) * ∏ i ∈ Tᶜ, cos (t * v i) - (1 - (∏ i ∈ T, cos (t * v i)) * ∏ i ∈ Tᶜ, cos (t * v i))
      = -((exp (-t ^ 2 / 2) - ∏ i ∈ T, cos (t * v i)) * ∏ i ∈ Tᶜ, cos (t * v i)) by ring, abs_neg, abs_mul]
    refine mul_le_of_le_one_right (abs_nonneg _) ?_
    rw [abs_prod]; exact prod_le_one₀ (fun i _ => abs_nonneg _) fun i _ => abs_cos_le_one _
  have hG : IntegrableOn (fun t => (1 - exp (-t ^ 2 / 2) * ∏ i ∈ Tᶜ, cos (t * v i)) / t ^ 2) (Set.Ioi 0) := by
    refine Integrable.mono' (hi.abs.add t1) (((by fun_prop : Continuous fun t : ℝ => 1 - exp (-t ^ 2 / 2) * ∏ i ∈ Tᶜ, cos (t * v i)).measurable.div (measurable_id.pow_const 2)).aestronglyMeasurable) (Filter.Eventually.of_forall fun t => ?_)
    have h4 := hpt t
    have h5 := abs_sub_abs_le_abs_sub ((1 - exp (-t ^ 2 / 2) * ∏ i ∈ Tᶜ, cos (t * v i)) / t ^ 2) ((1 - ∏ i, cos (t * v i)) / t ^ 2)
    rw [norm_eq_abs]; simp only [Pi.add_apply]; linarith
  have h4 := head_gain Tᶜ v (V := ∑ i, v i ^ 2) (by rw [← hT, sum_add_sum_compl]) (fun i hi => h2 i (mem_compl.1 hi)) (fun i hi => h3 i (mem_compl.1 hi)) hG
  have h5 := setIntegral_mono_on (hG.sub t1) hi measurableSet_Ioi fun t _ => by
    simp only [Pi.sub_apply]; linarith [(abs_le.1 (hpt t)).2]
  simp only [Pi.sub_apply] at h5
  rw [integral_sub hG t1] at h5
  have h6 := mul_le_mul_of_nonneg_left h5 (show 0 ≤ 2 / π by positivity)
  have q0 : 0 ≤ ∑ i ∈ T, v i ^ 4 := sum_nonneg fun i _ => by positivity
  have h7 : 2 / π ≤ 2 / 3 := by gcongr; exact pi_gt_three.le
  have h8 := mul_le_mul h7 t2 (setIntegral_nonneg measurableSet_Ioi fun t _ => by positivity) (by norm_num)
  linarith

/-! ### The case of small coefficients -/

lemma small_case : ∃ d > 0, ∀ (n : ℕ) (a : Fin n → ℝ) (s b N : ℝ), b = 1 ∨ b = -1 → N = s ^ 2 + ∑ i, a i ^ 2 → 0 < N →
    s ^ 2 ≤ d ^ 2 * N → (∀ i, a i ^ 2 ≤ d ^ 2 * N) →
    let f : Cube n → ℝ := fun x => if lin a x = s then b else Real.sign (lin a x - s)
    2 / π ≤ (Ex f) ^ 2 + ∑ i, (Ex fun x => f x * sg (x i)) ^ 2 := by
  obtain ⟨δ, hδ, h⟩ := regular_halfspaces_threshold
  refine ⟨min (δ / 2) (1 / 2), by positivity, fun n a s b N hb hN N0 hs ha => ?_⟩
  set d := min (δ / 2) (1 / 2) with hd
  have d0 : 0 < d := by positivity
  have d1 : d ≤ δ / 2 := min_le_left _ _
  have d2 : d ≤ 1 / 2 := min_le_right _ _
  set M := ∑ i, a i ^ 2 with hM
  have hMN : 3 / 4 * N ≤ M := by
    have : d ^ 2 ≤ 1 / 4 := by nlinarith
    nlinarith
  have M0 : 0 < M := by linarith
  have r0 : 0 < (√M)⁻¹ := inv_pos.2 (sqrt_pos.2 M0)
  set r := (√M)⁻¹ with hr
  have r2 : r ^ 2 * M = 1 := by rw [hr, inv_pow, sq_sqrt M0.le, inv_mul_cancel₀ M0.ne']
  have h1 := h n (r • a) (r * s) b hb (by simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← mul_sum]; exact r2) fun i => by
    refine abs_le_of_sq_le_sq ?_ hδ.le
    rw [Pi.smul_apply, smul_eq_mul, mul_pow]
    have h3 : a i ^ 2 ≤ δ ^ 2 * M := by
      have h4 : d ^ 2 ≤ δ ^ 2 / 4 := by nlinarith
      have h5 := ha i
      nlinarith [sq_nonneg δ]
    calc _ ≤ r ^ 2 * (δ ^ 2 * M) := by gcongr
      _ = δ ^ 2 := by linear_combination δ ^ 2 * r2
  have e : ∀ x : Cube n, (if lin (r • a) x = r * s then b else Real.sign (lin (r • a) x - r * s)) = if lin a x = s then b else Real.sign (lin a x - s) := fun x => by
    rw [lin_smul, ← mul_sub, sign_smul r0]
    simp only [mul_right_inj' r0.ne']
  simp only [e] at h1
  exact h1

/-! ### The theorem -/

/-- The coefficients `a` and the threshold form one list `v`: entry `none` is `-s`, entry `some i` is `a i`. If the entries in some set `T` have norm `σ > 0`
and are at most `δ σ`, and all other entries, however many, are at most `2 σ`, then the sign of `a.x - s`, with either value `b` on ties, has weight at least
`2 / π` on degrees zero and one. -/
theorem large_coefficients : ∃ δ > 0, ∀ (n : ℕ) (a : Fin n → ℝ) (s b σ : ℝ) (T : Finset (Option (Fin n))), b = 1 ∨ b = -1 → 0 < σ →
    let v : Option (Fin n) → ℝ := fun i => i.elim (-s) a
    ∑ i ∈ T, v i ^ 2 = σ ^ 2 → (∀ i ∈ T, |v i| ≤ δ * σ) → (∀ i ∉ T, |v i| ≤ 2 * σ) →
    let f : Cube n → ℝ := fun x => if lin a x = s then b else Real.sign (lin a x - s)
    2 / π ≤ (Ex f) ^ 2 + ∑ i, (Ex fun x => f x * sg (x i)) ^ 2 := by
  obtain ⟨d, hd, hsmall⟩ := small_case
  have hk := k0_pos
  set K := 8 / (0.00008 * k0) with hK
  have K0 : 0 < K := by positivity
  refine ⟨min d (d ^ 2 / (K + 1)), by positivity, fun n a s b σ T hb hσ => ?_⟩
  set δ := min d (d ^ 2 / (K + 1)) with hδ
  have δ0 : 0 < δ := by positivity
  have δ1 : δ ≤ d := min_le_left _ _
  have δ2 : K * δ ^ 2 ≤ d ^ 4 := by
    have h1 : δ * (K + 1) ≤ d ^ 2 := by rw [← le_div_iff₀ (by positivity)]; exact min_le_right _ _
    have h2 := pow_le_pow_left₀ (by positivity) h1 2
    have h3 : K * δ ^ 2 ≤ (δ * (K + 1)) ^ 2 := by nlinarith [sq_nonneg δ, mul_nonneg K0.le (sq_nonneg δ), mul_nonneg (sq_nonneg K) (sq_nonneg δ)]
    calc _ ≤ _ := h3
      _ ≤ _ := h2
      _ = _ := by ring
  intro v hT hTδ hT2 f
  set N := ∑ i, v i ^ 2 with hN
  have hN' : N = s ^ 2 + ∑ i, a i ^ 2 := by rw [hN, Fintype.sum_option]; simp only [v, Option.elim, neg_sq]
  have hNσ : σ ^ 2 ≤ N := by rw [← hT]; exact sum_le_univ_sum_of_nonneg fun i => sq_nonneg _
  have N0 : 0 < N := lt_of_lt_of_le (by positivity) hNσ
  have hf : ∀ x, f x * (lin a x - s) = |lin a x + -s| := fun x => by
    simp only [f]
    split_ifs with h
    · rw [h]; simp
    · rw [sign_mul_abs', sub_eq_add_neg]
  have hW := weight_ge a s f hf
  rw [← hN'] at hW
  -- it is enough to bound the first moment
  have enough : 2 / π * N ≤ (Ex fun x => |lin a x + -s|) ^ 2 → 2 / π ≤ (Ex f) ^ 2 + ∑ i, (Ex fun x => f x * sg (x i)) ^ 2 := fun h => by
    refine le_of_mul_le_mul_left ?_ N0
    linarith
  by_cases hbig : ∃ i, N < 1.57 * v i ^ 2
  · obtain ⟨i, hi⟩ := hbig
    refine enough ?_
    have h1 := pow_le_pow_left₀ (abs_nonneg _) (moment_ge a s i) 2
    rw [sq_abs] at h1
    refine le_trans ?_ h1
    have h2 : 2 / π * 1.57 ≤ 1 := by rw [div_mul_eq_mul_div, div_le_one pi_pos]; linarith [pi_gt_d2]
    have h3 : 2 / π * N ≤ 2 / π * (1.57 * v i ^ 2) := by gcongr
    have h4 := mul_le_mul_of_nonneg_right h2 (sq_nonneg (v i))
    change _ ≤ v i ^ 2
    linarith
  push Not at hbig
  -- the list divided by `σ`
  set u : Option (Fin n) → ℝ := fun i => σ⁻¹ * v i with hu
  have hu2 : ∀ i, u i ^ 2 = σ⁻¹ ^ 2 * v i ^ 2 := fun i => mul_pow _ _ _
  have huN : ∑ i, u i ^ 2 = σ⁻¹ ^ 2 * N := by simp only [hu2, ← mul_sum, hN]
  have habs : ∀ i, |u i| = |v i| / σ := fun i => by rw [hu, abs_mul, abs_of_pos (inv_pos.2 hσ), inv_mul_eq_div]
  have hue : ∀ i, u i = i.elim (-(σ⁻¹ * s)) (σ⁻¹ • a) := fun i => by
    rcases i with - | i <;> simp [hu, v]
  obtain ⟨m1, m2⟩ := moment_list (σ⁻¹ • a) (σ⁻¹ * s)
  simp only [← hue] at m1 m2
  have hE : Ex (fun x => |lin a x + -s|) = σ * Ex (fun x => |lin (σ⁻¹ • a) x + -(σ⁻¹ * s)|) := by
    rw [← Ex_mul_left]
    refine Ex_congr fun x => ?_
    have h : ∀ y, σ * |y| = |σ * y| := fun y => by rw [abs_mul, abs_of_pos hσ]
    rw [h, lin_smul]; congr 1; field_simp
  have uT : ∑ i ∈ T, u i ^ 2 = 1 := by simp only [hu2, ← mul_sum, hT]; field_simp
  have key := list_moment T u uT (fun i hi => by rw [habs, div_le_iff₀ hσ]; exact hT2 i hi)
    (fun i _ => by rw [huN, hu2]; have := mul_le_mul_of_nonneg_left (hbig i) (sq_nonneg σ⁻¹); linarith) m1
  rw [← m2] at key
  set V := ∑ i, u i ^ 2 with hV
  have hVN : V * σ ^ 2 = N := by rw [huN]; field_simp
  have V1 : 1 ≤ V := by rw [← uT]; exact sum_le_univ_sum_of_nonneg fun i => sq_nonneg _
  have rV : 1 ≤ √V := one_le_sqrt.2 V1
  set q := ∑ i ∈ T, u i ^ 4 with hq
  set β := ∑ i ∈ Tᶜ, u i ^ 4 / V ^ 2 with hβ
  have β0 : 0 ≤ β := sum_nonneg fun i _ => by positivity
  rcases le_total (8 * q) (k0 * √V * (0.00008 * β)) with h | h
  · refine enough ?_
    have h1 : k0 * √V ≤ Ex fun x => |lin (σ⁻¹ • a) x + -(σ⁻¹ * s)| := by linarith
    have h2 := pow_le_pow_left₀ (by positivity) h1 2
    rw [mul_pow, k0_sq, sq_sqrt (by linarith)] at h2
    rw [hE, mul_pow, ← hVN]
    nlinarith [mul_le_mul_of_nonneg_left h2 (sq_nonneg σ)]
  -- now all coefficients are small
  have uδ : ∀ i ∈ T, u i ^ 2 ≤ δ ^ 2 := fun i hi => by
    rw [← sq_abs, habs]
    have : |v i| / σ ≤ δ := by rw [div_le_iff₀ hσ]; exact hTδ i hi
    gcongr
  have hqδ : q ≤ δ ^ 2 := by
    calc q ≤ ∑ i ∈ T, δ ^ 2 * u i ^ 2 := sum_le_sum fun i hi => by have := uδ i hi; nlinarith [sq_nonneg (u i)]
      _ = _ := by rw [← mul_sum, uT, mul_one]
  have hβd : β ≤ d ^ 4 := by
    refine le_trans ?_ δ2
    have h1 : k0 * (0.00008 * β) ≤ 8 * δ ^ 2 := by
      calc _ ≤ k0 * (0.00008 * β) * √V := le_mul_of_one_le_right (by positivity) rV
        _ = k0 * √V * (0.00008 * β) := by ring
        _ ≤ 8 * δ ^ 2 := by linarith
    rw [hK, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; linarith
  have hsm : ∀ i, u i ^ 2 ≤ d ^ 2 * V := fun i => by
    by_cases hi : i ∈ T
    · have h1 : δ ^ 2 ≤ d ^ 2 := by gcongr
      nlinarith [uδ i hi, sq_nonneg d]
    · have h1 : u i ^ 4 / V ^ 2 ≤ d ^ 4 := (single_le_sum (f := fun i => u i ^ 4 / V ^ 2) (fun i _ => by positivity) (mem_compl.2 hi)).trans hβd
      rw [div_le_iff₀ (by positivity)] at h1
      refine (sq_le_sq₀ (sq_nonneg _) (by positivity)).1 ?_
      linarith
  have hvm : ∀ i, v i ^ 2 ≤ d ^ 2 * N := fun i => by
    have h1 := mul_le_mul_of_nonneg_right (hsm i) (sq_nonneg σ)
    rw [mul_assoc, hVN, hu2] at h1
    refine le_trans (le_of_eq ?_) h1
    field_simp
  exact hsmall n a s b N hb hN' N0 (by simpa [v] using hvm none) fun i => hvm (some i)

end Halfspace
