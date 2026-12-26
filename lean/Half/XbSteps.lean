import Half.XbFlip

/-! # Quantitative comparison on the two parity classes -/

namespace Halfspace.X
open Real Finset
noncomputable section
variable {n : ℕ} {k : Fin n → ℤ} {R L C u l q : ℝ} {v : Fin n → ℝ}
  {A : Finset (Fin n)} {B D : Cube n → ℝ} {ψ : ℝ → ℝ}

structure Dense (k : Fin n → ℤ) (R L : ℝ) : Prop where
  pos : 0 < N k
  rpos : 0 ≤ R
  lpos : 0 < L
  fourth : theta k ≤ R ^ 2
  many : N k ≤ L ^ 2 * ((ones k).card - 45 : ℝ)

lemma large_N (hn : 0 < N k) (hz : z k ≤ 2 / 10 ^ 8) : 10 ^ 15 ≤ N k := by
  have h := (div_le_iff₀ (sqrt_pos.2 hn)).mp hz
  have hh := pow_le_pow_left₀ (by norm_num) h 2
  rw [mul_pow, sq_sqrt hn.le] at hh
  linarith

lemma dense_narrow (hn : 0 < N k) (hz : z k ≤ 2 / 10 ^ 8) (ht : theta k ≤ 1.04)
    (hm : 0.98 * N k ≤ (ones k).card) : Dense k 1.025 1.02 :=
  ⟨hn, by norm_num, by norm_num, by linarith, by linarith [large_N hn hz]⟩

lemma dense_general (hn : 0 < N k) (hz : z k ≤ 2 / 10 ^ 8) (ht : theta k ≤ 3.5)
    (hm : N k / 6 ≤ (ones k).card) : Dense k 2 2.5 :=
  ⟨hn, by norm_num, by norm_num, by linarith, by linarith [large_N hn hz]⟩

def Step (k : Fin n → ℤ) (B : Cube n → ℝ) (C : ℝ) : Prop :=
  ∀ j : ℤ, |E k (j + 2) B - E k j B| ≤ C * z k

lemma Dense.step (h : Dense k R L) (hD : Mask A D) (ha : A.card ≤ 45)
    (hv : dot v v ≤ 1) (hψ : Test ψ u l q) (hc : (8*u + 34*l + 154*q) * R * L ≤ C) :
    Step k (fun x => D x * ψ (lin v x)) C := by
  let I := ones k \ A
  have hI : ((ones k).card : ℝ) ≤ I.card + (A.card : ℝ) := by exact_mod_cast card_le_card_sdiff_add_card
  have ha' : (A.card : ℝ) ≤ 45 := by exact_mod_cast ha
  have he : N k ≤ L ^ 2 * I.card := h.many.trans (mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _))
  have hl := h.lpos
  have hn := h.pos
  have hm : 0 < (I.card : ℝ) := pos_of_mul_pos_right (hn.trans_le he) (sq_nonneg _)
  have hi : ∀ i ∈ I, k i = 1 := fun i hi => (mem_filter.mp (mem_sdiff.mp hi).1).2
  have hs : √(N k) ≤ L * √I.card := by
    rw [sqrt_le_iff, mul_pow, sq_sqrt hm.le]
    exact ⟨by positivity, he⟩
  have hu := hψ.u0
  have hv' := hψ.l0
  have hq := hψ.q0
  have hr := h.rpos
  intro j
  refine (flip_bound hn hr h.fourth j hv hD hψ hi (fun _ h' => (mem_sdiff.mp h').2) hm).trans ?_
  rw [z, ← mul_div_assoc, mul_one, div_le_div_iff₀ (sqrt_pos.2 hm) (sqrt_pos.2 hn)]
  refine (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ (8*u+34*l+154*q)*R)).trans ?_
  rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hc (sqrt_nonneg _)

lemma Step.dist (h : Step k B C) (j : ℤ) (m : ℕ) :
    |E k (j + 2 * m) B - E k j B| ≤ m * (C * z k) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.cast_succ, Nat.cast_succ, mul_add, mul_one, ← add_assoc, add_mul, one_mul]
    exact (abs_sub_le _ (E k (j + 2 * m) B) _).trans ((add_le_add (h _) ih).trans (add_comm _ _).le)

lemma Step.abs_dist (h : Step k B C) (j p : ℤ) (hp : j % 2 = p % 2) :
    |E k j B - E k p B| ≤ (↑(|j - p| / 2 : ℤ) : ℝ) * (C * z k) := by
  rcases le_total p j with hl | hl
  all_goals have hh := abs_nonneg (j-p)
  · have e : j = p + 2 * ((|j - p| / 2).toNat : ℤ) := by rw [abs_of_nonneg (sub_nonneg.mpr hl)]; omega
    have h' := h.dist p (|j - p| / 2).toNat
    rw [← e, ← Int.cast_natCast, Int.toNat_of_nonneg (by omega)] at h'
    exact h'
  · have e : p = j + 2 * ((|j - p| / 2).toNat : ℤ) := by rw [abs_of_nonpos (sub_nonpos.mpr hl)]; omega
    have h' := h.dist j (|j - p| / 2).toNat
    rw [← e, abs_sub_comm, ← Int.cast_natCast, Int.toNat_of_nonneg (by omega)] at h'
    exact h'

end
end Halfspace.X
