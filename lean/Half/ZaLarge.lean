import Half.HeadMain
import Half.HeadRemarks
import Half.ZMain
import Half.ZaHead

/-! # Regular part of size 1/45000000, with the remaining entries at most twice its norm

Normalize the regular part to have norm one. The first moment test bounds
the fourth sum on the complement. For an intermediate sum use the long
interval without returns forced by the regular part. For smaller sums the
whole variable vector satisfies the regular theorem after normalization.
-/

namespace Halfspace
open Real Finset

private lemma rescale_rule_3000 {n : ℕ} (a : Fin n → ℝ) (s b : ℝ) {r : ℝ} (hr : 0 < r)
    (x : Cube n) :
    (if lin (r • a) x = r*s then b else Real.sign (lin (r • a) x - r*s)) =
    (if lin a x = s then b else Real.sign (lin a x - s)) := by
  rw [lin_smul, ← mul_sub, sign_smul hr]
  simp only [mul_right_inj' hr.ne']

private theorem unit_part_3000 (n : ℕ) (a : Fin n → ℝ) (s b : ℝ) (T : Finset (Option (Fin n)))
    (hb : b = 1 ∨ b = -1) :
    let v : Option (Fin n) → ℝ := fun i => i.elim (-s) a
    ∑ i ∈ T, v i ^ 2 = 1 → (∀ i ∈ T, |v i| ≤ 1 / 45000000) → (∀ i ∉ T, |v i| ≤ 2) →
    let f : Cube n → ℝ := fun x => if lin a x = s then b else Real.sign (lin a x - s)
    2 / π ≤ (Ex f) ^ 2 + ∑ i, (Ex fun x => f x * sg (x i)) ^ 2 := by
  intro v hT hsmall hcap f
  let V := ∑ i, v i ^ 2
  have hV : 1 ≤ V := by rw [← hT]; exact sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
  have hV0 : 0 < V := by linarith
  have hN : V = s^2 + ∑ i, a i^2 := by simp [V, v, Fintype.sum_option]
  by_contra! hlow
  have hf (x) : f x * (lin a x - s) = |lin a x + -s| := by
    unfold f
    split_ifs with h
    · rw [h]; simp
    rw [sign_mul_abs', sub_eq_add_neg]
  have hW := weight_ge a s f hf
  rw [← hN] at hW
  have hm := hW.trans_lt (mul_lt_mul_of_pos_left hlow hV0)
  have hk := k0_pos
  have h₁ : (Ex fun x => |lin a x + -s|) < k0 * √V := by
    apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
    rw [mul_pow, k0_sq, sq_sqrt hV0.le, mul_comm]
    exact hm
  have h₂ (i : Option (Fin n)) (_ : i ∉ T) : 1.57 * v i ^ 2 ≤ V := by
    have h := pow_le_pow_left₀ (abs_nonneg _) (moment_ge a s i) 2
    rw [sq_abs] at h
    have hπ : 2 / π * 1.57 ≤ 1 := by
      rw [div_mul_eq_mul_div, div_le_one pi_pos]; linarith [pi_gt_d2]
    have hi : v i ^ 2 < V * (2/π) := h.trans_lt hm
    linarith only [hi, mul_le_mul_of_nonneg_left hπ hV0.le]
  obtain ⟨hint, heq⟩ := moment_list a s
  have hg := list_moment T v hT hcap h₂ hint
  rw [← heq] at hg
  let β := ∑ i ∈ Tᶜ, v i^4 / V^2
  have hβ : 0 ≤ β := sum_nonneg fun _ _ => by positivity
  have hq : ∑ i ∈ T, v i^4 ≤ (1/45000000:ℝ)^2 := by
    calc
      _ ≤ ∑ i ∈ T, (1/45000000:ℝ)^2 * v i^2 := by
        apply sum_le_sum
        intro i hi
        have h := pow_le_pow_left₀ (abs_nonneg _) (hsmall i hi) 2
        rw [sq_abs] at h
        rw [show v i^4 = v i^2 * v i^2 by ring]
        exact mul_le_mul_of_nonneg_right h (sq_nonneg _)
      _ = _ := by rw [← mul_sum, hT, mul_one]
  have hcost : √V * β ≤ 6.3 / 10 ^ 11 := by
    change k0 * √V * (1 + 0.00008 * β) - _ ≤ _ at hg
    linarith only [hg, h₁, hq, mul_le_mul_of_nonneg_right X.k0_lower
      (show 0 ≤ √V * β by positivity)]
  have hβ' : β ≤ (1/10^7:ℝ)^2 := by
    by_contra! h
    exact h₁.not_ge (Z.Head.intermediate a s T hT hsmall hV hq (by linarith) hcost)
  have hentry (i) : v i ^ 2 ≤ 1/10^7 * V := by
    by_cases hi : i ∈ T
    · have h := pow_le_pow_left₀ (abs_nonneg _) (hsmall i hi) 2
      rw [sq_abs] at h
      linarith only [h, hV]
    have h := (single_le_sum (f := fun j => v j^4 / V^2) (fun _ _ => by positivity)
      (mem_compl.mpr hi)).trans hβ'
    rw [div_le_iff₀ (by positivity)] at h
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, ← pow_mul]
    exact h
  let M := ∑ i, a i^2
  have hs : s^2 ≤ 1/10^7 * V := by simpa [v] using hentry none
  have hM : 0.9 * V ≤ M := by unfold M; linarith only [hN, hV, hs]
  have hM0 : 0 < M := by linarith
  let r := (√M)⁻¹
  have hr : 0 < r := by positivity
  have hr2 : r^2*M = 1 := by unfold r; rw [inv_pow, sq_sqrt hM0.le, inv_mul_cancel₀ hM0.ne']
  have hunit : ∑ i, (r • a) i ^ 2 = 1 := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← mul_sum]; exact hr2
  have hbound (i) : |(r • a) i| ≤ 1/3000 := by
    apply abs_le_of_sq_le_sq _ (by norm_num)
    rw [Pi.smul_apply, smul_eq_mul, mul_pow]
    have hi : a i ^ 2 ≤ 1/10^7 * V := hentry (some i)
    calc
      _ ≤ r^2 * ((1/3000)^2 * M) :=
        mul_le_mul_of_nonneg_left (by linarith only [hM, hi]) (sq_nonneg _)
      _ = _ := by rw [mul_left_comm, hr2, mul_one]
  have h := regular_halfspaces_threshold_3000 n (r • a) (r*s) b hb hunit hbound
  simp only [rescale_rule_3000 a s b hr] at h
  exact hlow.not_ge h

/-- The threshold is included in the coefficient list, with either convention on ties. -/
theorem large_coefficients_3000 (n : ℕ) (a : Fin n → ℝ) (s b σ : ℝ)
    (T : Finset (Option (Fin n))) (hb : b = 1 ∨ b = -1) (hσ : 0 < σ) :
    let v : Option (Fin n) → ℝ := fun i => i.elim (-s) a
    ∑ i ∈ T, v i ^ 2 = σ ^ 2 → (∀ i ∈ T, |v i| ≤ 1 / 45000000 * σ) → (∀ i ∉ T, |v i| ≤ 2 * σ) →
    let f : Cube n → ℝ := fun x => if lin a x = s then b else Real.sign (lin a x - s)
    2 / π ≤ (Ex f) ^ 2 + ∑ i, (Ex fun x => f x * sg (x i)) ^ 2 := by
  intro v hT hsmall hcap
  have hr := inv_pos.mpr hσ
  let u : Option (Fin n) → ℝ := fun i => i.elim (-(σ⁻¹*s)) (σ⁻¹ • a)
  have hu (i) : u i = σ⁻¹ * v i := by cases i <;> simp [u,v]
  have he (i) : |u i| = |v i| / σ := by rw [hu,abs_mul,abs_of_pos hr,inv_mul_eq_div]
  have h₁ : ∑ i ∈ T, u i ^ 2 = 1 := by simp only [hu,mul_pow,← mul_sum,hT]; field_simp
  have h := unit_part_3000 n (σ⁻¹ • a) (σ⁻¹*s) b T hb h₁
    (fun i hi => (he i).le.trans ((div_le_iff₀ hσ).mpr (hsmall i hi)))
    (fun i hi => (he i).le.trans ((div_le_iff₀ hσ).mpr (hcap i hi)))
  simpa only [rescale_rule_3000 a s b hr] using h

/-- Any number of coefficients can reach the cap of twice the regular norm. -/
theorem exists_large_3000 (k : ℕ) {s : ℝ} (hs : |s| ≤ 2) :
    ∃ (n : ℕ) (a : Fin n → ℝ) (σ : ℝ) (T : Finset (Option (Fin n))), 0 < σ ∧
      let v : Option (Fin n) → ℝ := fun i => i.elim (-s) a
      ∑ i ∈ T, v i ^ 2 = σ ^ 2 ∧ (∀ i ∈ T, |v i| ≤ 1 / 45000000 * σ) ∧
        (∀ i ∉ T, |v i| ≤ 2 * σ) ∧ k ≤ #{i | a i = 2 * σ} :=
  exists_large (δ := 1 / 45000000) (by norm_num) k hs

end Halfspace
