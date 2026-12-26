import Half.YaShifts
import Half.YaNorm

/-! # Enumeration of the two smallest balanced slices -/

namespace Halfspace.Y
open Real Finset
noncomputable section
variable {q n : ℕ}

def twoA : Slice 2 := ⟨![true, false], by decide⟩
def twoB : Slice 2 := ⟨neg twoA.val, by decide⟩

def fourA : Slice 4 := ⟨![true, true, false, false], by decide⟩
def fourB : Slice 4 := ⟨![true, false, true, false], by decide⟩
def fourC : Slice 4 := ⟨![true, false, false, true], by decide⟩
def fourD : Slice 4 := ⟨neg fourA.val, by decide⟩
def fourE : Slice 4 := ⟨neg fourB.val, by decide⟩
def fourF : Slice 4 := ⟨neg fourC.val, by decide⟩

lemma sum_two (f : Slice 2 → ℝ) : ∑ x, f x = f twoA + f twoB := by
  let e : Fin 2 → Slice 2 := ![twoA, twoB]
  have h : Function.Injective e := by
    have hh : ∀ i j, e i = e j → i = j := by decide
    exact fun i j => hh i j
  have hb := (Fintype.bijective_iff_injective_and_card e).mpr ⟨h, by rw [Fintype.card_fin, slice_card]; decide⟩
  rw [← Equiv.sum_comp (Equiv.ofBijective e hb), Fin.sum_univ_two]; rfl

set_option maxRecDepth 4000 in
lemma sum_four (f : Slice 4 → ℝ) : ∑ x, f x =
    f fourA + f fourB + f fourC + f fourD + f fourE + f fourF := by
  let e : Fin 6 → Slice 4 := ![fourA, fourB, fourC, fourD, fourE, fourF]
  have h : Function.Injective e := by
    have hh : ∀ i j, e i = e j → i = j := by decide
    exact fun i j => hh i j
  have hb := (Fintype.bijective_iff_injective_and_card e).mpr ⟨h, by rw [Fintype.card_fin, slice_card]; decide⟩
  rw [← Equiv.sum_comp (Equiv.ofBijective e hb)]
  simp [Fin.sum_univ_succ, e, add_assoc]

def rule (a : Fin n → ℝ) (b : Fin q → ℝ) (x : Slice n) (y : Cube q) := Real.sign (form a b x y)

lemma chiX_formula (a : Fin n → ℝ) (b : Fin q → ℝ) (i : Fin n) :
    chiX (rule a b) i = (∑ x : Slice n, bias b (lin a x.val) * sg (x.val i)) / Fintype.card (Slice n) := by
  simp only [chiX, E, Ex_mul_right]
  rfl

lemma chiY_formula (a : Fin n → ℝ) (b : Fin q → ℝ) (j : Fin q) :
    chiY (rule a b) j = (∑ x : Slice n, vec b (lin a x.val) j) / Fintype.card (Slice n) := rfl

lemma weight_two (a : Fin 2 → ℝ) (b : Fin q → ℝ) :
    weight (rule a b) = 2 * bias b (lin a twoA.val) ^ 2 +
      dot (vec b (lin a twoA.val)) (vec b (lin a twoA.val)) := by
  have he : lin a twoB.val = -lin a twoA.val := lin_neg _ _
  have hc : Fintype.card (Slice 2) = 2 := by rw [slice_card]; decide
  have hy : chiY (rule a b) = vec b (lin a twoA.val) := by
    funext j
    rw [chiY_formula, sum_two, hc, he, vec_neg]; push_cast; ring
  rw [weight, hy, dot_self_eq, Fin.sum_univ_two, chiX_formula, chiX_formula, sum_two, sum_two, hc, he, bias_neg]
  norm_num [twoB, twoA, neg, sg]
  ring

lemma weight_four (a : Fin 4 → ℝ) (b : Fin q → ℝ) :
    let s := lin a fourA.val
    let t := lin a fourB.val
    let u := lin a fourC.val
    weight (rule a b) = 4 / 9 * (bias b s ^ 2 + bias b t ^ 2 + bias b u ^ 2) +
      dot (vec b s + vec b t + vec b u) (vec b s + vec b t + vec b u) / 9 := by
  intro s t u
  have hd : lin a fourD.val = -s := lin_neg _ _
  have he : lin a fourE.val = -t := lin_neg _ _
  have hf : lin a fourF.val = -u := lin_neg _ _
  have hc : Fintype.card (Slice 4) = 6 := by rw [slice_card]; decide
  have hy : chiY (rule a b) = (1 / 3 : ℝ) • (vec b s + vec b t + vec b u) := by
    funext j
    rw [chiY_formula, sum_four, hc, hd, he, hf, vec_neg, vec_neg, vec_neg]
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, s, t, u]; push_cast; ring
  rw [weight, hy, dot_smul_left, dot_smul_right, dot_self_eq]
  have hx (i) : chiX (rule a b) i = (bias b s * sg (fourA.val i) +
      bias b t * sg (fourB.val i) + bias b u * sg (fourC.val i)) / 3 := by
    rw [chiX_formula, sum_four, hc, hd, he, hf, bias_neg, bias_neg, bias_neg]
    simp only [fourD, fourE, fourF, sg_neg, s, t, u]; push_cast; ring
  simp only [Fin.sum_univ_succ, hx, Finset.univ_eq_empty, sum_empty]
  norm_num [fourA, fourB, fourC, sg]
  unfold s t u
  norm_num [fourA, fourB, fourC]
  ring

end
end Halfspace.Y
