import Half.YaTransport
import Half.TieTools
import Half.SliceCos

/-! # A second majority on ties, and an example outside strict majority agreement -/

namespace Halfspace
open Finset Real Filter Topology

/-- Probability of exactly ⌊n/2⌋ plus signs in a fair n-bit cube. -/
noncomputable def tieProb (n : ℕ) : ℝ := (n.choose (n / 2) : ℝ) / ((2 ^ n : ℕ) : ℝ)

private lemma tieProb_eq (n : ℕ) : tieProb n = Y.pn n := by
  simp [tieProb, Y.pn]

section Ties

variable {n q : ℕ}

private lemma odd_sum_ne (hq : Odd q) (y : Cube q) : lin (fun _ => 1) y ≠ 0 := by
  rw [lin_one, Ne, sub_eq_zero]
  intro he
  have he' : 2 * #{i | y i = true} = q := by exact_mod_cast he
  obtain ⟨j, hj⟩ := hq
  omega

private lemma small_vote (y : Cube q) : |lin (fun _ => 1 / ((q : ℝ) + 1)) y| < 1 := by
  refine (lin_abs_le _ _).trans_lt ?_
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, abs_of_pos (by positivity),
    mul_one_div, div_lt_one (by positivity)]
  linarith

private lemma strict_vote (x : Cube n) (y : Cube q) (hx : lin (fun _ => 1) x ≠ 0) :
    let S := lin (fun _ => 1) x
    let T := lin (fun _ => 1 / ((q : ℝ) + 1)) y
    S + T ≠ 0 ∧ Real.sign (S + T) = Real.sign S := by
  intro S T
  have ht : |T| < 1 := small_vote y
  have hS : 1 ≤ |S| := by
    let z : ℤ := 2 * (#{i | x i = true} : ℤ) - n
    have he : S = z := by unfold z S; rw [lin_one]; push_cast; rfl
    have hz : z ≠ 0 := by intro h; apply hx; rw [show lin (fun _ => 1) x = z from he, h]; simp
    rw [he]
    exact_mod_cast Int.one_le_abs hz
  rcases le_or_gt S 0 with h | h
  · rw [abs_of_nonpos h] at hS
    have hl : S + T < 0 := by linarith [le_abs_self T]
    exact ⟨hl.ne, by rw [Real.sign_of_neg hl, Real.sign_of_neg (by linarith : S < 0)]⟩
  rw [abs_of_pos h] at hS
  have hl : 0 < S + T := by linarith [neg_le_abs T]
  exact ⟨hl.ne', by rw [Real.sign_of_pos hl, Real.sign_of_pos h]⟩

private lemma vote_scale (q : ℕ) :
    (fun _ : Fin q => 1 / ((q : ℝ) + 1)) = (1 / ((q : ℝ) + 1)) • (fun _ => (1 : ℝ)) := by
  funext i; simp

private lemma free_weight (n : ℕ) (hq : Odd q) :
    Y.weight (fun (_ : Y.Slice n) (y : Cube q) => Real.sign (lin (fun _ => 1) y)) =
      q * Y.pn (q - 1) ^ 2 := by
  let f := fun (_ : Y.Slice n) (y : Cube q) => Real.sign (lin (fun _ => 1) y)
  have hx (i : Fin n) : Y.chiX f i = 0 := by
    have h := Y.E_free_equiv neg (fun x y => f x y * sg (x.val i))
    simp only [f, lin_neg, Real.sign_neg, neg_mul, Y.E_neg] at h
    unfold Y.chiX f
    linarith
  have hy (i : Fin q) : Y.chiY f i = Y.pn (q - 1) := by
    unfold Y.chiY f
    rw [Y.E_onlyY]
    obtain ⟨j, rfl⟩ := hq
    rw [coef_symm, coef_odd, Nat.add_sub_cancel, Y.pn_even]
  change Y.weight f = _
  simp only [Y.weight, dot_self_eq, hx, hy, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_add]

/-- The first block decides every strict majority. The second decides exactly the ties. -/
theorem majority_on_ties (n q : ℕ) (hn : Even n) (hn' : 2 ≤ n) (hq : Odd q) :
    let a : Fin (n + q) → ℝ := Fin.append (fun _ : Fin n => 1)
      (fun _ : Fin q => 1 / ((q : ℝ) + 1))
    (∀ x, lin a x ≠ 0) ∧ W a = tieProb n ^ 2 * (n + q * tieProb (q - 1) ^ 2) := by
  intro a
  simp only [tieProb_eq]
  let e : Fin n ⊕ Fin q ≃ Fin (n + q) := finSumFinEquiv
  have hl : (fun i => a (e (.inl i))) = fun _ => (1 : ℝ) := by
    funext i; simp only [a, e, finSumFinEquiv_apply_left, Fin.append_left]
  have hr : (fun i => a (e (.inr i))) = fun _ => 1 / ((q : ℝ) + 1) := by
    funext i; simp only [a, e, finSumFinEquiv_apply_right, Fin.append_right]
  constructor
  · intro z
    obtain ⟨⟨x,y⟩, rfl⟩ := (Y.join e).surjective z
    rw [Y.lin_join, hl, hr]
    by_cases hx : lin (fun _ => 1) x = 0
    · rw [hx, zero_add, vote_scale, lin_smul]
      exact mul_ne_zero (by positivity) (odd_sum_ne hq y)
    exact (strict_vote x y hx).1
  rw [Y.W_join e, hl, hr, Y.weight_identity hn (by omega) _ (fun x y hx => (strict_vote x y hx).2)]
  have he (x : Y.Slice n) : lin (fun _ => 1) x.val = 0 := (Y.block_zero hn x.val).mpr x.property
  simp only [he, zero_add, vote_scale, lin_smul, sign_smul (by positivity : 0 < 1 / ((q : ℝ) + 1))]
  rw [free_weight n hq]

/-- Let the odd second block grow. -/
theorem majority_on_ties_limit (n : ℕ) :
    Tendsto (fun j : ℕ => tieProb n ^ 2 * ((n : ℝ) + ((2*j+1 : ℕ) : ℝ) * tieProb (2*j) ^ 2))
      atTop (𝓝 (tieProb n ^ 2 * (n + 2 / π))) := by
  simp only [tieProb_eq]
  simpa only [Y.pn_even, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using
    (tie_lim.const_add (n : ℝ)).const_mul (Y.pn n ^ 2)

/-- Then let the even first block grow, scaling the excess by its size. -/
theorem majority_on_ties_excess :
    Tendsto (fun j : ℕ => ((2*j : ℕ) : ℝ) *
      (tieProb (2*j) ^ 2 * (((2*j : ℕ) : ℝ) + 2 / π) - 2 / π))
      atTop (𝓝 (2 / π * (2 / π - 1 / 2))) := by
  have hz : Tendsto (fun j : ℕ => tie j ^ 2) atTop (𝓝 0) := by
    have hh := tie_lim.div_atTop (tendsto_atTop_add_const_right atTop 1
      ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop (by norm_num : (0 : ℝ) < 2)))
    refine hh.congr (fun j => ?_)
    field_simp
  have he : Tendsto (fun j : ℕ => 2 * (j : ℝ) * (2 / π - (2 * j + 1 / 2) * tie j ^ 2))
      atTop (𝓝 0) := by
    refine squeeze_zero (fun j => ?_) (fun j => ?_) hz
    · have h := tie_upper j
      rw [div_eq_mul_inv] at h
      rw [div_eq_mul_inv (2 : ℝ) π]
      exact mul_nonneg (by positivity) (by linarith)
    have hl := tie_lower j
    rw [lt_div_iff₀ (by positivity)] at hl
    have hu := tie_upper j
    rw [div_eq_mul_inv (4 : ℝ) π] at hu
    rw [div_eq_mul_inv (1 : ℝ) π] at hl
    rw [div_eq_mul_inv (2 : ℝ) π]
    linarith [sq_nonneg (tie j)]
  have hl := ((tie_lim.sub hz).mul_const (2 / π - 1 / 2)).sub he
  rw [sub_zero, sub_zero] at hl
  refine hl.congr (fun j => ?_)
  rw [tieProb_eq, Y.pn_even]
  push_cast
  ring

end Ties

/-! ## A halfspace outside strict majority agreement -/

section Seven

/-- Agreement on the strict points of the affine form gives a weak
inequality on each positive point of the homogeneous form and its antipode. -/
private lemma antipodes {m : ℕ} {v k : Fin m → ℝ} {u : ℝ}
    (h : ∀ x, u + lin k x ≠ 0 → Real.sign (lin v x) = Real.sign (u + lin k x))
    (x : Cube m) (hx : lin v x = 1) : |u| ≤ lin k x := by
  rw [abs_le]
  constructor
  · by_contra! hn
    have hg : u + lin k x < 0 := by linarith
    have hh := h x hg.ne
    rw [hx, Real.sign_of_pos one_pos, Real.sign_of_neg hg] at hh
    norm_num at hh
  · by_contra! hn
    have hg : 0 < u + lin k (neg x) := by rw [lin_neg]; linarith
    have hh := h (neg x) hg.ne'
    rw [lin_neg, hx, Real.sign_of_neg (by norm_num), Real.sign_of_pos hg] at hh
    norm_num at hh

private lemma trit_zero {x : ℝ} (h : x = 0 ∨ x = 1 ∨ x = -1) (hl : 0 ≤ x) (hh : x < 1) :
    x = 0 := by rcases h with h | h | h <;> linarith

/-- Write a,b for the two heavy coefficients, c,d,e for the middle three
and f,g for the last two. Each inequality comes from a point of margin one. -/
private lemma force_zero {a b c d e f g u : ℝ}
    (ha : a ≤ 1) (hb : b = 0 ∨ b = 1 ∨ b = -1)
    (hf : f = 0 ∨ f = 1 ∨ f = -1) (hg : g = 0 ∨ g = 1 ∨ g = -1)
    (h0 : |u| ≤ -a - b + c + d + e + f + g)
    (h1 : |u| ≤ -a + b - c + d + e - f + g)
    (h2 : |u| ≤ -a + b - c + d + e + f - g)
    (h3 : |u| ≤ -a + b + c - d + e - f + g)
    (h4 : |u| ≤ -a + b + c - d + e + f - g)
    (h5 : |u| ≤ -a + b + c + d - e - f + g)
    (h6 : |u| ≤ a - b - c - d + e + f + g)
    (h7 : |u| ≤ a - b - c + d - e + f + g)
    (h8 : |u| ≤ a - b + c - d - e + f + g)
    (h9 : |u| ≤ a - b + c - d + e - f - g)
    (h10 : |u| ≤ a - b + c + d - e - f - g)
    (h11 : |u| ≤ a + b - c - d - e - f + g)
    (h12 : |u| ≤ a + b - c - d - e + f - g)
    : u = 0 ∧ a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 ∧ f = 0 ∧ g = 0 := by
  have hu := abs_nonneg u
  have hb1 : b ≤ 1 := by rcases hb with h | h | h <;> linarith only [h]
  have hs : c + d + e ≤ 2 := by linarith only [h11,h12,hu,ha,hb1]
  -- The last two entries are nonnegative and each is bounded by all three middle entries.
  have hf0 : f = 0 := trit_zero hf (by linarith only [h0,h12,hu])
    (by linarith only [h1,h3,h9,h10,hu,hs])
  have hg0 : g = 0 := trit_zero hg (by linarith only [h0,h11,hu])
    (by linarith only [h2,h4,h9,h10,hu,hs])
  have hc : 0 ≤ c := by linarith only [h3,h10,hu,hf0]
  have hd : 0 ≤ d := by linarith only [h1,h10,hu,hf0]
  have he : 0 ≤ e := by linarith only [h1,h9,hu,hf0]
  -- With both light entries zero, summing the three tests with just
  -- one positive middle entry gives 2 b ≤ a.
  have hb0 : b = 0 := trit_zero hb (by linarith only [hu,h1,h12,hc])
    (by linarith only [h0,h6,h7,h8,hf0,hg0,hu,ha])
  have hc0 : c = 0 := by linarith only [hu,h1,h12,hb0,hc]
  have hd0 : d = 0 := by linarith only [hu,h3,h12,hb0,hd]
  have he0 : e = 0 := by linarith only [hu,h5,h12,hb0,he]
  have ha0 : a = 0 := by linarith only [hu,h0,h11,hb0,hc0,hd0,he0,hf0,hg0]
  have hu0 : u = 0 := abs_eq_zero.mp (by linarith only [hu,h0,ha0,hb0,hc0,hd0,he0,hf0,hg0])
  exact ⟨hu0,ha0,hb0,hc0,hd0,he0,hf0,hg0⟩

private lemma seven_strict (x : Cube 7) : lin ![4,3,2,2,2,1,1] x ≠ 0 := by
  let k : Fin 7 → ℤ := ![4,3,2,2,2,1,1]
  have he : (![4,3,2,2,2,1,1] : Fin 7 → ℝ) = fun i => (k i : ℝ) := by
    funext i; fin_cases i <;> norm_num [k]
  have hs : ∑ i, k i = 15 := by norm_num [k, Fin.sum_univ_succ]
  obtain ⟨l, hl⟩ := lin_int k x
  rw [he, hl, hs]
  have hn : (15 : ℤ) + 2 * l ≠ 0 := by omega
  exact_mod_cast hn

set_option maxHeartbeats 1000000 in
/-- No nonzero signed majority, even with a constant term, agrees
at every strict majority for this seven-variable halfspace. -/
theorem uncovered_seven :
    let a : Fin 7 → ℝ := ![4,3,2,2,2,1,1]
    (∀ x, lin a x ≠ 0) ∧ ∀ k : Option (Fin 7) → ℝ,
      (∀ i, k i = 0 ∨ k i = 1 ∨ k i = -1) → (∃ i, k i ≠ 0) →
      ∃ x : Cube 7, let K := k none + lin (fun i => k (some i)) x
                    K ≠ 0 ∧ Real.sign (lin a x) ≠ Real.sign K := by
  intro a
  refine ⟨seven_strict, ?_⟩
  rintro k hk ⟨i, hi⟩
  by_contra! h
  have ha : k (some 0) ≤ 1 := by rcases hk (some 0) with hh | hh | hh <;> linarith
  have hm := antipodes (v := a) (u := k none) (k := fun i => k (some i))
    (fun x hn => Classical.byContradiction fun he => h x ⟨hn, he⟩)
  have h0 := hm ![false,false,true,true,true,true,true] (by norm_num [a, lin, sg, Fin.sum_univ_succ])
  have h1 := hm ![false,true,false,true,true,false,true] (by norm_num [a, lin, sg, Fin.sum_univ_succ])
  have h2 := hm ![false,true,false,true,true,true,false] (by norm_num [a, lin, sg, Fin.sum_univ_succ])
  have h3 := hm ![false,true,true,false,true,false,true] (by norm_num [a, lin, sg, Fin.sum_univ_succ])
  have h4 := hm ![false,true,true,false,true,true,false] (by norm_num [a, lin, sg, Fin.sum_univ_succ])
  have h5 := hm ![false,true,true,true,false,false,true] (by norm_num [a, lin, sg, Fin.sum_univ_succ])
  have h6 := hm ![true,false,false,false,true,true,true] (by norm_num [a, lin, sg, Fin.sum_univ_succ])
  have h7 := hm ![true,false,false,true,false,true,true] (by norm_num [a, lin, sg, Fin.sum_univ_succ])
  have h8 := hm ![true,false,true,false,false,true,true] (by norm_num [a, lin, sg, Fin.sum_univ_succ])
  have h9 := hm ![true,false,true,false,true,false,false] (by norm_num [a, lin, sg, Fin.sum_univ_succ])
  have h10 := hm ![true,false,true,true,false,false,false] (by norm_num [a, lin, sg, Fin.sum_univ_succ])
  have h11 := hm ![true,true,false,false,false,false,true] (by norm_num [a, lin, sg, Fin.sum_univ_succ])
  have h12 := hm ![true,true,false,false,false,true,false] (by norm_num [a, lin, sg, Fin.sum_univ_succ])
  norm_num [lin, sg, Fin.sum_univ_succ] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  obtain ⟨hu,hA,hB,hC,hD,hE,hF,hG⟩ := force_zero (c := k (some 2)) (d := k (some 3))
    (e := k (some 4)) (u := k none) ha (hk (some 1)) (hk (some 5)) (hk (some 6))
    (by linarith only [h0]) (by linarith only [h1]) (by linarith only [h2])
    (by linarith only [h3]) (by linarith only [h4]) (by linarith only [h5])
    (by linarith only [h6]) (by linarith only [h7]) (by linarith only [h8])
    (by linarith only [h9]) (by linarith only [h10]) (by linarith only [h11])
    (by linarith only [h12])
  apply hi
  cases i with
  | none => exact hu
  | some j => fin_cases j <;> assumption

end Seven
end Halfspace
