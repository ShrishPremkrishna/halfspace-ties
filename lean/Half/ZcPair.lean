import Half.ZcGrid
import Half.YaCube

/-! # From a small free mean to a pair and its projection -/

namespace Halfspace.Z
open Real Finset X
noncomputable section
variable {n : ℕ} {k : Fin n → ℤ} {d : ℝ} {v u w b : Fin n → ℝ}

open Y in
lemma find_pair {a : Fin n → ℝ} (ha : ∑ i, a i ^ 2 = 1)
    (hm' : Ex (fun x => |lin a x|) < 0.739) :
    ∃ u, IsPair u ∧ 1 < dot a u := by
  have doneM : 0.74 ≤ Ex (fun x => |lin a x|) → ∃ u, IsPair u ∧ 1 < dot a u :=
    fun _ => by exfalso; linarith
  obtain ⟨A, -, hm, ⟨i, hi⟩, -, -⟩ := exists_max a ha
  rcases le_total 0.74 A with h | h
  · exact doneM ((h.trans hi.ge).trans (abs_le_first a i))
  have hd : ∀ j, |a j| < 1 := fun j => by linarith [hm j]
  have he : (univ.erase i).Nonempty := by
    by_contra! h0
    have h1 := add_sum_erase univ (fun j => a j ^ 2) (mem_univ i)
    rw [h0, sum_empty, ha, ← sq_abs (a i), hi] at h1
    nlinarith [abs_nonneg (a i)]
  obtain ⟨j, hj, hj'⟩ := exists_max_image (univ.erase i) (fun m => |a m|) he
  have hij := (ne_of_mem_erase hj).symm
  have hmax : ∀ m, m ≠ i → |a m| ≤ |a j| := fun m hmi => hj' m (mem_erase.mpr ⟨hmi, mem_univ _⟩)
  rcases lt_or_ge 1 (|a i| + |a j|) with hq | hq
  · obtain ⟨u, hu, hu', -⟩ := Y.oriented_pair a hij
    exact ⟨u,hu,hu'.symm ▸ hq⟩
  apply doneM
  rcases le_total A 0.5 with h5 | h5
  · have hl : 0.74 ≤ radius 0.5 := radius_lower (by norm_num)
    exact le_trans (by norm_num) (integral_split ha hd (hi.le.trans h5) hl
      (fun m _ => hl.trans (radius_le (abs_nonneg _) ((hm m).trans h5))) le_rfl)
  rcases le_total A 0.64 with h6 | h6
  · exact cube_row ha hd hij hmax (hi.le.trans h) hq (l := 0.5) (H := 0.64) (t := 0.47) (L := 0.7217) (U := 0.7552)
      (by linarith) (by linarith) (radius_lower (by norm_num)) (radius_lower (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) ((hm j).trans h)
  rcases le_total A 0.7 with h7 | h7
  · exact cube_row ha hd hij hmax (hi.le.trans h) hq (l := 0.64) (H := 0.7) (t := 0.27) (L := 0.7082) (U := 0.7834)
      (by linarith) (by linarith) (radius_lower (by norm_num)) (radius_lower (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) ((hm j).trans h)
  exact cube_row ha hd hij hmax (hi.le.trans h) hq (l := 0.7) (H := 0.74) (t := 0.16) (L := 0.6989) (U := 0.7927)
    (by linarith) (by linarith) (radius_lower (by norm_num)) (radius_lower (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) ((hm j).trans h)


lemma pair_close (hv : dot v v = 1) (hm : Ex (fun x => |lin v x|) < 0.739) :
    ∃ u, IsPair u ∧ 1 < dot v u ∧ 1 - dot v u ^ 2 / 2 < 0.11^2 := by
  obtain ⟨u,hu,hq⟩ := find_pair ((dot_self_eq v).symm.trans hv) hm
  refine ⟨u,hu,hq,?_⟩
  set t := dot v u / 2
  have ht : dot v u = 2*t := by unfold t; ring
  have ht' : 0.5 < t := by linarith
  set r := √(dot (v - t • u) (v - t • u)) with hr
  have he : r^2 = 1 - 2*t^2 := by
    rw [hr, sq_sqrt (dot_self_nonneg _), dot_sub_self, hv, dot_smul_right, ht,
      dot_smul_left, dot_smul_right, hu.dot_self]; ring
  have hh : t + 0.35*r < 0.739 := (pair_projection _ _ hu _ ht).trans_lt hm
  have hb : r < 0.71 := by nlinarith only [he,ht']
  have hs : r < 0.11 := by
    by_contra! hn
    have hh' : t^2 ≤ (0.739-0.35*r)^2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    linarith only [he,hh',mul_nonneg (sub_nonneg.mpr hn) (sub_nonneg.mpr hb.le),hb,hn]
  rw [ht]
  have hr' : 0 ≤ r := sqrt_nonneg _
  nlinarith only [hs,he,hr']

/-- Project the pair off the profile, then subtract the projection
of the perturbation onto the resulting vector. -/
structure Projection (k : Fin n → ℤ) (v u w b : Fin n → ℝ) (t : ℝ) : Prop where
  pair : IsPair u
  shift : ∃ α : ℝ, |α| ≤ 0.000012 ∧ w = u - α • kr k
  orth : dot (kr k) w = 0
  norm : 1.998 ≤ dot w w ∧ dot w w ≤ 2
  lower : 0.5 < t
  upper : t < 0.71
  decomp : v = t • w + b
  perp : dot (kr k) b = 0
  perpU : dot b u = 0
  perpW : dot w b = 0
  small : √(dot b b) < 0.11

lemma project (h : Inner k 0 d) (hd : d < 0.017) (hv : dot v v = 1)
    (ho : dot (kr k) v = 0) (hu : IsPair u) (hq : 1 < dot v u)
    (hs : 1 - dot v u ^ 2 / 2 < 0.11^2) : ∃ w b t, Projection k v u w b t := by
  let β := dot (coeff k) u
  have hβ : |β| ≤ 0.034 := by
    have ht : ∀ i, |coeff k i| ≤ d := fun i => (abs_of_nonneg (h.toBase.coeff_nn i)).le.trans (h.bound i)
    exact (hu.abs_dot_le ht).trans (by linarith)
  have hβ' : β = z k * dot (kr k) u := dot_smul_left _ _ _
  let α := z k * β
  let w := u - α • kr k
  have hz := zpos h.pos
  have hα : |α| ≤ 0.000012 := by
    rw [show α = z k * β from rfl,abs_mul,abs_of_pos hz]
    exact (mul_le_mul h.small hβ (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have he : z k ^ 2 * N k = 1 := by rw [z_sq h.pos,div_mul_cancel₀ _ h.pos.ne']
  have hw : dot (kr k) w = 0 := by
    unfold w α
    rw [dot_sub_right,dot_smul_right,dot_kr,hβ']
    linear_combination -dot (kr k) u * he
  have hn : dot w u = dot w w := by
    conv_rhs => rhs; unfold w
    rw [dot_sub_right,dot_smul_right,dot_comm w (kr k),hw,mul_zero,sub_zero]
  have he' : dot w w = 2 - β^2 := by
    rw [← hn]
    unfold w α
    rw [dot_sub_left,dot_smul_left,hu.dot_self,hβ']; ring
  have hh : 1.998 ≤ dot w w := by nlinarith only [he',sq_abs β,abs_nonneg β,hβ]
  have hh' : dot w w ≤ 2 := by linarith only [he',sq_nonneg β]
  have hwp : 0 < dot w w := by linarith
  have hq' : dot v w = dot v u := by
    unfold w
    rw [dot_sub_right,dot_smul_right,dot_comm v (kr k),ho,mul_zero,sub_zero]
  let t := dot v u / dot w w
  let b := v - t • w
  have ht : t * dot w w = dot v u := div_mul_cancel₀ _ hwp.ne'
  have ht₁ : 0.5 < t := (lt_div_iff₀ hwp).mpr (by linarith)
  have ht₂ : t < 0.71 := by
    have hcs := dot_cs v w
    rw [hv,hq'] at hcs
    have hup : dot v u ≤ 1.415 := by nlinarith only [hcs,hh']
    exact (div_lt_iff₀ hwp).mpr (by linarith)
  have hu' : dot b u = 0 := by unfold b; rw [dot_sub_left,dot_smul_left,hn,ht,sub_self]
  have hb : dot (kr k) b = 0 := by unfold b; rw [dot_sub_right,dot_smul_right,hw,ho]; ring
  have hw' : dot w b = 0 := by
    unfold b
    rw [dot_sub_right,dot_smul_right,dot_comm w v,hq',ht,sub_self]
  refine ⟨w,b,t,hu,⟨α,hα,rfl⟩,hw,⟨hh,hh'⟩,ht₁,ht₂,by unfold b; abel,hb,hu',hw',?_⟩
  have ht' : dot v u ≤ 2*t := by
    linarith only [ht,mul_le_mul_of_nonneg_left hh' (show 0 ≤ t by linarith)]
  have he'' : dot b b = 1 - t * dot v u := by
    unfold b
    rw [dot_sub_self,hv,dot_smul_left,dot_smul_right,dot_smul_right,hq',ht]; ring
  apply (sqrt_lt' (by norm_num : (0:ℝ) < 0.11)).mpr
  linarith only [he'',hs,mul_le_mul_of_nonneg_right ht' (show 0 ≤ dot v u by linarith)]

end
end Halfspace.Z
