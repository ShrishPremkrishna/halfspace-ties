import Half.RemarksTies
import Half.RMain

/-! # Quantitative remarks on majority and the scope of the theorems -/

namespace Halfspace
open Real Finset Filter Topology

private lemma tieProb_pn (n : ℕ) : tieProb n = Y.pn n := by
  simp [tieProb, Y.pn]

private lemma prob_even (j : ℕ) : tieProb (2*j) = tie j := by
  rw [tieProb_pn, Y.pn_even]

/-- Homogeneous signs with value zero on ties have zero mean. -/
theorem homogeneous_mean_zero (n : ℕ) (a : Fin n → ℝ) :
    Ex (fun x => Real.sign (lin a x)) = 0 := by
  have h := Ex_equiv neg (fun x => Real.sign (lin a x))
  simp only [lin_neg, Real.sign_neg, Ex_neg] at h
  linarith

/-- Odd majorities certify optimality of the limiting constant. -/
theorem odd_majority_weight (j : ℕ) :
    let a : Fin (2*j+1) → ℝ := fun _ => 1
    (∀ x, lin a x ≠ 0) ∧ W a = ((2*j+1 : ℕ) : ℝ) * tieProb (2*j) ^ 2 := by
  intro a
  constructor
  · intro x
    rw [lin_one, Ne, sub_eq_zero]
    intro he
    have hh : 2 * #{i | x i = true} = 2*j+1 := by exact_mod_cast he
    omega
  · rw [W, prob_even]
    rw [sum_congr rfl fun i _ => by unfold a; rw [coef_symm i, coef_odd]]
    simp

theorem odd_majority_limit :
    Tendsto (fun j : ℕ => W (fun _ : Fin (2*j+1) => (1:ℝ))) atTop (𝓝 (2/π)) := by
  refine tie_lim.congr (fun j => ?_)
  rw [(odd_majority_weight j).2, prob_even]
  push_cast; rfl

theorem even_majority_weight (n : ℕ) (hn : Even n) (h2 : 2 ≤ n) :
    W (fun _ : Fin n => (1:ℝ)) = n * tieProb n ^ 2 ∧ n * tieProb n ^ 2 < 2/π := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have h := majority_even n hn (by omega)
  have he := W_smul (fun _ : Fin n => (1:ℝ)) (show 0 < (√(n:ℝ))⁻¹ by positivity)
  simp only [Pi.smul_def, smul_eq_mul, mul_one] at he
  have ht : (n:ℝ) * tieProb n ^ 2 = n * (n.choose (n/2) : ℝ) ^ 2 / 4 ^ n := by
    rw [tieProb_pn, Y.pn, div_pow, ← pow_mul, mul_comm n 2, pow_mul, mul_div_assoc']
    norm_num
  rw [ht, ← h.1, he]
  exact ⟨rfl, he ▸ h.2⟩

private lemma even_mass_limit :
    Tendsto (fun j : ℕ => ((2*j : ℕ) : ℝ) * tieProb (2*j) ^ 2) atTop (𝓝 (2/π)) := by
  have hz : Tendsto (fun j : ℕ => tie j ^ 2) atTop (𝓝 0) := by
    have hh := tie_lim.div_atTop (tendsto_atTop_add_const_right atTop 1
      ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop (by norm_num : (0 : ℝ) < 2)))
    refine hh.congr (fun j => ?_)
    field_simp
  have hh := tie_lim.sub hz
  rw [sub_zero] at hh
  refine hh.congr (fun j => ?_)
  rw [prob_even]; push_cast; ring

/-- The first-order deficit of majority with zero on ties. -/
theorem even_majority_deficit :
    Tendsto (fun j : ℕ => ((2*j : ℕ) : ℝ) *
      (2 / π - ((2*j : ℕ) : ℝ) * tieProb (2*j) ^ 2)) atTop (𝓝 (1 / π)) := by
  have hh := (even_mass_limit.mul_const (2/π)).sub majority_on_ties_excess
  rw [show 2 / π * (2 / π) - 2 / π * (2 / π - 1 / 2) = 1 / π by ring] at hh
  refine hh.congr (fun j => ?_)
  ring

/-- The contribution from the odd free block decreases at every step. -/
theorem odd_majority_decreasing :
    StrictAnti (fun j : ℕ => ((2*j+1 : ℕ) : ℝ) * tieProb (2*j) ^ 2) := by
  refine strictAnti_nat_of_succ_lt fun j => ?_
  rw [prob_even, prob_even, tie_succ]
  push_cast
  rw [mul_pow, div_pow]
  have hj : (0:ℝ) ≤ j := by positivity
  have ht := tie_pos j
  field_simp
  nlinarith

private lemma gap_lower (n : ℕ) (hn : Even n) :
    1 / 2 < 2 / (π * tieProb n ^ 2) - n := by
  obtain ⟨j, rfl⟩ := hn.two_dvd
  rw [prob_even, ← div_div, lt_sub_iff_add_lt, lt_div_iff₀ (by have := tie_pos j; positivity)]
  have h := tie_upper j
  push_cast
  rw [div_eq_mul_inv (4 : ℝ) π] at h
  rw [div_eq_mul_inv (2 : ℝ) π]
  linarith

/-- Bounds for the squared target on the balanced slice. -/
theorem tie_gap_bounds (n : ℕ) (hn : Even n) (h2 : 2 ≤ n) :
    1 / 2 < 2 / (π * tieProb n ^ 2) - n ∧ 2 / (π * tieProb n ^ 2) - n < 0.55 := by
  refine ⟨gap_lower n hn, ?_⟩
  rcases h2.eq_or_lt with h | h
  · subst n
    norm_num [tieProb, Nat.choose]
    field_simp
    linarith [pi_gt_d4]
  have hr : (2:ℝ) < n := by exact_mod_cast h
  have hpos := Y.pn_pos n
  rw [tieProb_pn, ← div_div, sub_lt_iff_lt_add, div_lt_iff₀ (by positivity)]
  refine (Y.pn_wallis hn h2).trans_lt (mul_lt_mul_of_pos_right ?_ (by positivity))
  have ht : 1 / (8 * (n:ℝ) + 4) < 0.05 := by rw [div_lt_iff₀ (by positivity)]; linarith
  linarith

theorem tie_gap_limit :
    Tendsto (fun j : ℕ => 2 / (π * tieProb (2*j) ^ 2) - ((2*j : ℕ) : ℝ))
      atTop (𝓝 (1 / 2)) := by
  have hh := even_majority_deficit.div even_mass_limit (by positivity)
  rw [show 1 / π / (2 / π) = 1 / 2 by field_simp] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with j hj
  simp only [Pi.div_apply, prob_even]
  have ht := tie_pos j
  field_simp

/-- The consequence of the squared slice bound, stated as a scalar implication. -/
theorem slice_deficit (n : ℕ) (hn : Even n) (h2 : 2 ≤ n) (w : ℝ)
    (hw : (1 - 1 / ((n : ℝ) - 1) ^ 2) / 2 ≤ w) :
    2 / π - 1 / (n : ℝ) ^ 2 ≤ tieProb n ^ 2 * (n + w) := by
  have hr : (2:ℝ) ≤ n := by exact_mod_cast h2
  have hp : 0 < (n:ℝ) := by linarith
  have hm : 0 < (n:ℝ) - 1 := by linarith
  have hh : (n:ℝ) * tieProb n ^ 2 ≤ 2 / 3 := by
    have h := gap_lower n hn
    have ht : 0 < tieProb n := by rw [tieProb_pn]; exact Y.pn_pos n
    rw [← div_div, lt_sub_iff_add_lt, lt_div_iff₀ (by positivity)] at h
    have hπ : (2 : ℝ) / π ≤ 2 / 3 := by gcongr; exact pi_gt_three.le
    linarith [sq_nonneg (tieProb n)]
  have hc : (n : ℝ) * (1 / 2 + 1 / (8 * n + 4) - w) ≤ 3 / 2 := by
    have h1 : (n:ℝ) * (1 / (8 * n + 4)) ≤ 1 / 8 := by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have h3 : (n:ℝ) * (1 / ((n:ℝ) - 1) ^ 2) ≤ 2 := by
      rw [mul_one_div, div_le_iff₀ (by positivity)]; nlinarith
    linarith [mul_le_mul_of_nonneg_left hw hp.le]
  have h4 : (1 / 2 + 1 / (8 * n + 4) - w) * tieProb n ^ 2 ≤ 1 / (n:ℝ)^2 := by
    rw [le_div_iff₀ (by positivity)]
    linarith [mul_le_mul hc hh (by positivity) (by norm_num)]
  have h := Y.pn_wallis hn h2
  rw [← tieProb_pn] at h
  linarith

theorem regular_dimension (n : ℕ) (a : Fin n → ℝ) (ha : ∑ i, a i ^ 2 = 1)
    (hd : ∀ i, |a i| ≤ 1 / 3000) : 9000000 ≤ n := by
  have h := sum_le_sum (s := univ) fun i _ => pow_le_pow_left₀ (abs_nonneg _) (hd i) 2
  simp only [sq_abs, ha, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  exact_mod_cast (show (9000000:ℝ) ≤ n by linarith)

theorem large_dimension (n : ℕ) (v : Option (Fin n) → ℝ) (σ : ℝ)
    (T : Finset (Option (Fin n))) (hσ : 0 < σ) (hT : ∑ i ∈ T, v i ^ 2 = σ ^ 2)
    (hd : ∀ i ∈ T, |v i| ≤ 1 / 45000000 * σ) : 45000000 ^ 2 ≤ n + 1 := by
  have h := sum_le_sum fun i hi => pow_le_pow_left₀ (abs_nonneg _) (hd i hi) 2
  simp only [sq_abs, hT, sum_const, nsmul_eq_mul] at h
  have hh : (45000000:ℝ) ^ 2 ≤ T.card := by
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos hσ)
    linarith
  have ht := card_le_univ T
  simp only [Fintype.card_option, Fintype.card_fin] at ht
  exact le_trans (by exact_mod_cast hh : 45000000 ^ 2 ≤ T.card) ht

/-- Without a specified dimension, either the full gain holds in all dimensions
or a witness against it makes the finite hypothesis false. -/
theorem unspecified_dimension (c : ℝ) (hc : 0 < c) :
    ∃ N : ℕ, (∀ n : ℕ, n ≤ N → ∀ a : Fin n → ℝ, ∑ i, a i ^ 2 = 1 →
      (∀ x, lin a x ≠ 0) → 2 / π + c * ∑ i, a i ^ 4 ≤ W a) →
    (∀ (n : ℕ) (a : Fin n → ℝ), ∑ i, a i ^ 2 = 1 → (∀ x, lin a x ≠ 0) →
      2 / π + min (c / 2) (1 / 10 ^ 7) * ∑ i, a i ^ 4 ≤ W a) ∧
    (∀ (n : ℕ) (a : Fin n → ℝ) (s b : ℝ), b = 1 ∨ b = -1 →
      let f : Cube n → ℝ := fun x => if lin a x = s then b else Real.sign (lin a x - s)
      2 / π ≤ (Ex f) ^ 2 + ∑ i, (Ex fun x => f x * sg (x i)) ^ 2) := by
  by_cases h : ∀ (n : ℕ) (a : Fin n → ℝ), ∑ i, a i ^ 2 = 1 → (∀ x, lin a x ≠ 0) →
      2 / π + c * ∑ i, a i ^ 4 ≤ W a
  · refine ⟨0, fun _ => ⟨?_, ?_⟩⟩
    · intro n a ha hf
      exact le_trans (add_le_add_right (mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (show c / 2 ≤ c by linarith))
        (by positivity)) _) (h n a ha hf)
    have hom := h
    intro n a s b hb f
    obtain ⟨t, ht, he⟩ := Y.remove_ties a s b hb
    have h0 : ∀ x, lin (Fin.cons (-t) a) x ≠ 0 := by
      intro x
      rw [Y.prepend]
      cases x 0
      · have hh := ht (neg (Fin.tail x))
        rw [lin_neg] at hh
        simp only [sg, Bool.false_eq_true, ↓reduceIte]
        intro hx; apply hh; linarith
      · have hh := ht (Fin.tail x)
        simp only [sg, ↓reduceIte]
        intro hx; apply hh; linarith
    have hf : f = fun x => Real.sign (lin a x - t) := funext he
    rw [hf, ← W_cons]
    have hw := R.normalize (c := c) _ h0 (hom (n+1))
    exact le_trans (le_add_of_nonneg_right (by positivity)) hw
  push Not at h
  obtain ⟨n, a, ha, hf, hlt⟩ := h
  exact ⟨n, fun hh => False.elim (hlt.not_ge (hh n le_rfl a ha hf))⟩

/-- Signed integer sums over the cube. The two branches fix the first bit. -/
private def signedSum : (n : ℕ) → (Fin n → ℤ) → (Fin n → ℤ) → ℤ → ℤ → ℤ
  | 0, _, _, s, t => (if 0 < s then 1 else if s < 0 then -1 else 0) * t
  | n+1, a, b, s, t =>
    signedSum n (Fin.tail a) (Fin.tail b) (s + a 0) (t + b 0) +
    signedSum n (Fin.tail a) (Fin.tail b) (s - a 0) (t - b 0)

private lemma signedSum_spec (n : ℕ) (a b : Fin n → ℤ) (s t : ℤ) :
    Ex (fun x => Real.sign ((s:ℝ) + lin (fun i => (a i : ℝ)) x) *
        ((t:ℝ) + lin (fun i => (b i : ℝ)) x)) =
      (signedSum n a b s t : ℝ) / 2 ^ n := by
  induction n generalizing s t with
  | zero =>
    simp only [lin, Finset.univ_eq_empty, sum_empty, add_zero, Ex_const, signedSum, pow_zero, div_one]
    rcases lt_trichotomy s 0 with hs | hs | hs
    · rw [ite_eq_right (by omega), ite_eq_left hs, Real.sign_of_neg (by exact_mod_cast hs)]
      push_cast; rfl
    · subst s; norm_num
    · rw [ite_eq_left hs, Real.sign_of_pos (by exact_mod_cast hs)]
      push_cast; rfl
  | succ n ih =>
    rw [Ex_succ, Ex_div, Ex_add, signedSum]
    have h1 := ih (Fin.tail a) (Fin.tail b) (s + a 0) (t + b 0)
    have h2 := ih (Fin.tail a) (Fin.tail b) (s - a 0) (t - b 0)
    simp only [lin_cons, sg, ite_true, Bool.false_eq_true, ite_false, mul_one, mul_neg,
      ← add_assoc, ← sub_eq_add_neg, Fin.tail_def, Int.cast_add, Int.cast_sub] at h1 h2 ⊢
    rw [h1, h2, pow_succ, ← add_div, div_div]

private lemma seven_coef (i : Fin 7) :
    Ex (fun x => Real.sign (lin ![4,3,2,2,2,1,1] x) * sg (x i)) =
      ((![72,48,32,32,32,16,16] : Fin 7 → ℤ) i : ℝ) / 2 ^ 7 := by
  let a : Fin 7 → ℤ := ![4,3,2,2,2,1,1]
  let b : Fin 7 → ℤ := fun j => if j = i then 1 else 0
  have ha : (fun j => (a j : ℝ)) = ![4,3,2,2,2,1,1] := by
    funext j; fin_cases j <;> norm_num [a]
  have hb (x : Cube 7) : lin (fun j => (b j : ℝ)) x = sg (x i) := by
    simp [b, lin, ite_mul]
  have h := signedSum_spec 7 a b 0 0
  have hc : signedSum 7 a b 0 0 = (![72,48,32,32,32,16,16] : Fin 7 → ℤ) i := by
    unfold a b
    fin_cases i <;> decide +kernel
  simpa only [hc, ha, hb, Int.cast_zero, zero_add] using h

theorem seven_weight :
    W ![4,3,2,2,2,1,1] = 173 / 256 ∧ 2 / π < W ![4,3,2,2,2,1,1] := by
  have h : W ![4,3,2,2,2,1,1] = 173 / 256 := by
    simp only [W, seven_coef]
    norm_num [Fin.sum_univ_succ]
  rw [h, div_lt_div_iff₀ pi_pos (by norm_num)]
  exact ⟨rfl, by linarith [pi_gt_three]⟩

end Halfspace
