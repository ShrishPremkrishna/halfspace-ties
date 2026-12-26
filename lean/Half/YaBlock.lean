import Half.YaNorm
import Half.Threshold

/-! # Fourier weight for a block deciding every strict majority -/

namespace Halfspace.Y
open Real Finset
noncomputable section
variable {n q : ℕ}

def blockWeight (f : Cube n → Cube q → ℝ) : ℝ :=
  (∑ i, (Ex fun x => Ex fun y => f x y * sg (x i)) ^ 2) +
  ∑ j, (Ex fun x => Ex fun y => f x y * sg (y j)) ^ 2

lemma block_coef (hn : Even n) (hn' : 0 < n) (i : Fin n) :
    Ex (fun x : Cube n => Real.sign (lin (fun _ => 1) x) * sg (x i)) = pn n := by
  obtain ⟨m, hm⟩ := hn.two_dvd
  cases m with
  | zero => omega
  | succ m =>
    suffices h : n = 2*m + 1 + 1 by
      clear hm
      subst n
      rw [coef_symm, coef_even, show 2*m + 1 + 1 = 2 * (m + 1) by ring, pn_even]
    omega

lemma block_zero (hn : Even n) (x : Cube n) :
    lin (fun _ => 1) x = 0 ↔ #{i | x i = true} = n / 2 := by
  rw [lin_one, sub_eq_zero]
  have h : 2 ∣ n := hn.two_dvd
  have he : 2 * (#{i | x i = true} : ℝ) = n ↔ 2 * #{i | x i = true} = n := by norm_cast
  rw [he]
  omega

lemma on_slice (hn : Even n) (g : Cube n → ℝ) :
    Ex (fun x => if lin (fun _ => 1) x = 0 then g x else 0) =
      pn n * ((∑ x : Slice n, g x.val) / Fintype.card (Slice n)) := by
  simp only [Ex, block_zero hn, ← sum_filter]
  rw [sum_subtype (p := fun x : Cube n => #{i | x i = true} = n / 2) _
    (fun x => by simp) g, pn, ← slice_card]
  have := slice_pos n
  field_simp

lemma split_block (hn : Even n) (f g : Cube n → Cube q → ℝ)
    (hf : ∀ x y, lin (fun _ => 1) x ≠ 0 → f x y = Real.sign (lin (fun _ => 1) x)) :
    Ex (fun x => Ex fun y => f x y * g x y) =
    Ex (fun x => Ex fun y => Real.sign (lin (fun _ => 1) x) * g x y) +
    pn n * E (fun x y => f x.val y * g x.val y) := by
  rw [E, ← on_slice hn (fun x => Ex fun y => f x y * g x y), ← Ex_add]
  refine Ex_congr fun x => ?_
  by_cases hx : lin (fun _ => 1) x = 0
  · simp [hx]
  · simp [hx, fun y => hf x y hx]

lemma Ex_coordinate (j : Fin q) : Ex (fun y : Cube q => sg (y j)) = 0 := by
  have h := Ex_equiv (fl j) (fun y => sg (y j))
  simp only [sg_fl, ite_true, Ex_neg] at h
  linarith

lemma weight_identity (hn : Even n) (hn' : 0 < n) (f : Cube n → Cube q → ℝ)
    (hf : ∀ x y, lin (fun _ => 1) x ≠ 0 → f x y = Real.sign (lin (fun _ => 1) x)) :
    blockWeight f = pn n ^ 2 * (n + weight (fun x : Slice n => f x.val)) := by
  let g : Slice n → Cube q → ℝ := fun x => f x.val
  have hx (i : Fin n) : Ex (fun x => Ex fun y => f x y * sg (x i)) = pn n + pn n * chiX g i := by
    have h := split_block hn f (fun x _ => sg (x i)) hf
    simp only [Ex_const, block_coef hn hn'] at h
    exact h
  have hy (j : Fin q) : Ex (fun x => Ex fun y => f x y * sg (y j)) = pn n * chiY g j := by
    have h := split_block hn f (fun _ y => sg (y j)) hf
    simp only [Ex_mul_left, Ex_coordinate, mul_zero, Ex_const, zero_add] at h
    exact h
  have ex (i) : (pn n + pn n * chiX g i) ^ 2 =
      pn n ^ 2 + 2 * pn n ^ 2 * chiX g i + pn n ^ 2 * chiX g i ^ 2 := by ring
  change blockWeight f = pn n ^ 2 * (n + weight g)
  simp only [blockWeight, hx, hy, ex, mul_pow, sum_add_distrib, ← mul_sum, chiX_total hn,
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, weight, dot_self_eq]
  ring

theorem block_bound (hs : ∀ n, Even n → 0 < n → SliceBound n) (hn : 0 < n)
    (a : Fin n → ℝ) (b : Fin q → ℝ)
    (hf : ∀ x y, lin a x + lin b y ≠ 0)
    (hh : ∀ x y, lin (fun _ => 1) x ≠ 0 →
      Real.sign (lin a x + lin b y) = Real.sign (lin (fun _ => 1) x)) :
    2 / π < blockWeight (fun x y => Real.sign (lin a x + lin b y)) := by
  rcases Nat.even_or_odd n with h | h
  · rw [weight_identity h hn _ hh]
    exact hs n h hn q a b (fun x y => hf x.val y)
  · have he (x : Cube n) : lin (fun _ => 1) x ≠ 0 := by
      rw [lin_one, Ne, sub_eq_zero]
      intro he
      have he' : 2 * #{i | x i = true} = n := by exact_mod_cast he
      obtain ⟨j, hj⟩ := h
      omega
    have hm := (majority_odd n h).1
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    have hu : W (fun _ : Fin n => (√(n : ℝ))⁻¹) = W (fun _ : Fin n => 1) := by
      have h1 := W_smul (fun _ : Fin n => (1 : ℝ)) (by positivity : 0 < (√(n : ℝ))⁻¹)
      rw [show (√(n : ℝ))⁻¹ • (fun _ : Fin n => (1 : ℝ)) = fun _ => (√(n : ℝ))⁻¹ by funext; simp] at h1
      exact h1
    rw [hu, W] at hm
    unfold blockWeight
    refine lt_of_lt_of_le ?_ (le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _))
    simp only [fun x y => hh x y (he x), Ex_const]
    exact lt_of_le_of_lt (le_add_of_nonneg_right (by positivity : 0 ≤ 1 / (π * n))) hm

end
end Halfspace.Y
