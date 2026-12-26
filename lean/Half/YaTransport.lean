import Half.YaBlock

/-! # Splitting off and orienting a majority block -/

namespace Halfspace.Y
open Real Finset
noncomputable section
variable {n q m : ℕ}

def join (e : Fin n ⊕ Fin q ≃ Fin m) : Cube n × Cube q ≃ Cube m :=
  (Equiv.sumArrowEquivProdArrow _ _ _).symm.trans (Equiv.arrowCongr e (Equiv.refl Bool))

@[simp] lemma left_join (e : Fin n ⊕ Fin q ≃ Fin m) (x : Cube n) (y : Cube q) (i : Fin n) :
    join e (x, y) (e (.inl i)) = x i := by simp [join]

@[simp] lemma right_join (e : Fin n ⊕ Fin q ≃ Fin m) (x : Cube n) (y : Cube q) (j : Fin q) :
    join e (x, y) (e (.inr j)) = y j := by simp [join]

lemma lin_join (e : Fin n ⊕ Fin q ≃ Fin m) (v : Fin m → ℝ) (x : Cube n) (y : Cube q) :
    lin v (join e (x, y)) = lin (fun i => v (e (.inl i))) x + lin (fun j => v (e (.inr j))) y := by
  unfold lin
  rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
  simp

lemma Ex_join (e : Fin n ⊕ Fin q ≃ Fin m) (f : Cube m → ℝ) :
    Ex f = Ex (fun x => Ex fun y => f (join e (x, y))) := by
  have h := Fintype.card_congr e
  simp only [Fintype.card_sum, Fintype.card_fin] at h
  unfold Ex
  rw [← Equiv.sum_comp (join e), Fintype.sum_prod_type, ← sum_div, div_div,
    show (2 : ℝ) ^ m = 2 ^ n * 2 ^ q by rw [← pow_add, h]]
  ring

lemma W_join (e : Fin n ⊕ Fin q ≃ Fin m) (v : Fin m → ℝ) :
    W v = blockWeight (fun x y => Real.sign
      (lin (fun i => v (e (.inl i))) x + lin (fun j => v (e (.inr j))) y)) := by
  rw [W, ← Equiv.sum_comp e, Fintype.sum_sum_type, blockWeight]
  congr 1
  · refine sum_congr rfl fun i _ => ?_
    rw [Ex_join e]
    simp only [lin_join, left_join]
  · refine sum_congr rfl fun j _ => ?_
    rw [Ex_join e]
    simp only [lin_join, right_join]

def blockSign (k : Fin m → ℝ) (i : Fin m) : ℝ := if k i = -1 then -1 else 1

def turn (k : Fin m → ℝ) : Equiv.Perm (Cube m) :=
  let f : Cube m → Cube m := fun x i => if k i = -1 then !(x i) else x i
  have h : Function.Involutive f := fun x => by
    funext i
    by_cases h : k i = -1 <;> simp [f, h]
  ⟨f, f, h, h⟩

lemma turn_sg (k : Fin m → ℝ) (x : Cube m) (i : Fin m) :
    sg (turn k x i) = blockSign k i * sg (x i) := by
  by_cases h : k i = -1 <;> simp [turn, blockSign, h, sg_not]

lemma turn_lin (v k : Fin m → ℝ) (x : Cube m) :
    lin v (turn k x) = lin (fun i => v i * blockSign k i) x := by simp [lin, turn_sg, mul_assoc]

lemma turn_W (v k : Fin m → ℝ) : W v = W (fun i => v i * blockSign k i) := by
  refine sum_congr rfl fun i _ => ?_
  rw [← Ex_equiv (turn k)]
  have he (x : Cube m) : Real.sign (lin v (turn k x)) * sg (turn k x i) =
      blockSign k i * (Real.sign (lin (fun j => v j * blockSign k j) x) * sg (x i)) := by
    rw [turn_lin, turn_sg]; ring
  rw [Ex_congr he, Ex_mul_left, mul_pow, show blockSign k i ^ 2 = 1 by unfold blockSign; split <;> norm_num, one_mul]

theorem homogeneous_flat (hs : ∀ n, Even n → 0 < n → SliceBound n)
    (v k : Fin m → ℝ) (hk : ∀ i, k i = 0 ∨ k i = 1 ∨ k i = -1)
    (hne : ∃ i, k i ≠ 0) (hf : ∀ x, lin v x ≠ 0)
    (ha : ∀ x, lin k x ≠ 0 → Real.sign (lin v x) = Real.sign (lin k x)) :
    2 / π < W v := by
  let T := {i : Fin m // k i ≠ 0}
  let F := {i : Fin m // ¬k i ≠ 0}
  let n := Fintype.card T
  let q := Fintype.card F
  let l : Fin n ≃ T := (Fintype.equivFin T).symm
  let r : Fin q ≃ F := (Fintype.equivFin F).symm
  let e : Fin n ⊕ Fin q ≃ Fin m := (Equiv.sumCongr l r).trans (Equiv.sumCompl fun i => k i ≠ 0)
  have hn : 0 < n := Fintype.card_pos_iff.mpr (by obtain ⟨i, hi⟩ := hne; exact ⟨⟨i,hi⟩⟩)
  have hl : (fun i => k (e (.inl i)) * blockSign k (e (.inl i))) = fun _ => (1 : ℝ) := by
    funext i
    have h0 : k (e (.inl i)) ≠ 0 := (l i).property
    rcases (hk _).resolve_left h0 with h1 | h1 <;> norm_num [blockSign, h1]
  have hr : (fun j => k (e (.inr j)) * blockSign k (e (.inr j))) = (0 : Fin q → ℝ) := by
    funext j
    have h0 : k (e (.inr j)) = 0 := not_ne_iff.mp (r j).property
    simp only [h0, zero_mul, Pi.zero_apply]
  rw [turn_W v k, W_join e]
  refine block_bound hs hn _ _ ?_ ?_
  · intro x y
    have := hf (turn k (join e (x, y)))
    rwa [turn_lin, lin_join] at this
  · intro x y
    have := ha (turn k (join e (x, y)))
    simp only [turn_lin, lin_join, hl, hr, lin_zero, add_zero] at this
    exact this

end
end Halfspace.Y
