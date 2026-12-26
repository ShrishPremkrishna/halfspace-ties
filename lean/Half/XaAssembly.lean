import Half.XaProfile
import Half.XaThreshold

/-! # Assembly of the explicit estimate from finite lattice bounds -/

namespace Halfspace.X
open Real Finset

variable {n : ℕ}

lemma reflect (a : Fin n → ℝ) :
    W (fun i => |a i|) = W a ∧ ((∀ x, lin a x ≠ 0) → ∀ x, lin (fun i => |a i|) x ≠ 0) := by
  let f : Cube n → Cube n := fun x i => if a i < 0 then !(x i) else x i
  have inv : Function.Involutive f := fun x => by
    funext i
    by_cases hi : a i < 0 <;> simp [f, hi]
  let e : Cube n ≃ Cube n := ⟨f, f, inv, inv⟩
  have he (x : Cube n) : lin (fun i => |a i|) x = lin a (e x) := by
    refine sum_congr rfl fun i _ => ?_
    change |a i| * sg (x i) = a i * sg (f x i)
    by_cases hi : a i < 0
    · simp [f, hi, abs_of_neg hi, sg_not]
    · simp [f, hi, abs_of_nonneg (le_of_not_gt hi)]
  constructor
  · refine sum_congr rfl fun i _ => ?_
    rw [← Ex_equiv e (fun x => Real.sign (lin a x) * sg (x i))]
    by_cases hi : a i < 0
    · have hi' (x : Cube n) : sg (e x i) = -sg (x i) := by change sg (f x i) = _; simp [f, hi, sg_not]
      simp only [he, hi', mul_neg, Ex_neg, neg_sq]
    · have hi' (x : Cube n) : sg (e x i) = sg (x i) := by change sg (f x i) = _; simp [f, hi]
      simp only [he, hi']
  · exact fun ht x => by rw [he]; exact ht _

theorem homogeneous
    (he : ∀ n, EarlyClaim n)
    (hc : ∀ {n : ℕ} (k : Fin n → ℤ) p d, Profile k p d → Estimates k p d)
    (hz : ∀ {n : ℕ} (k : Fin n → ℤ) d, Profile k 0 d → Central k) :
    Homogeneous := by
  intro n v hv hd hb hj hf
  obtain ⟨heq, hfree⟩ := reflect v
  let a : Fin n → ℝ := fun i => |v i|
  have ha0 (i) : 0 ≤ a i := abs_nonneg _
  have ha : ∑ i, a i ^ 2 = 1 := by simpa only [a, sq_abs] using hv
  have h4 : (∑ i, a i ^ 4) = ∑ i, v i ^ 4 := by
    exact sum_congr rfl fun i _ => by unfold a; rw [← abs_pow, abs_of_nonneg (by positivity)]
  rw [← heq, ← h4]
  rw [← h4] at hb
  obtain ⟨A, hA, hmax, ⟨i, hi⟩, hlow, hhigh⟩ := exists_max a ha
  have hs : A ≤ 0.00013 := by rw [← hi, abs_of_nonneg (ha0 i)]; exact hd i
  have hβ : √(∑ i, a i ^ 4) ≤ 1.61 / 10 ^ 8 := by
    rw [sqrt_le_left (by norm_num)]
    linarith
  rcases select ha hmax hA hs hlow hhigh with h | ⟨t, ht⟩
  · exact h
  rcases ht with ⟨ht, hD, ht'⟩ | ⟨U, hu, hu1, hu2, ht, hD⟩
  · exact early_hit (he n) hc hz ha ha0 hmax hA hs hβ (by simpa only [a, abs_abs] using hj)
      (hfree hf) ht hD ht'
  · exact late_hit hc hz ha0 hβ (hfree hf) hu hu1 hu2 ht hD

theorem homogeneous_small (reg : Homogeneous) (n : ℕ) (a : Fin n → ℝ) (ha : ∑ i, a i ^ 2 = 1)
    (hd : ∀ i, |a i| ≤ 1 / 10 ^ 9) (ht : ∀ x, lin a x ≠ 0) :
    2 / π + 1 / 10 ^ 7 * ∑ i, a i ^ 4 ≤ W a := by
  obtain ⟨_, _, _, ⟨j, _⟩, _⟩ := exists_max a ha
  exact reg n a ha (fun i => by linarith [hd i]) (by linarith [fourth_le a ha hd])
    ⟨j, fun i _ => hd i⟩ ht

end Halfspace.X
