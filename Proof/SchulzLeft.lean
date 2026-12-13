module

public import Proof.SchulzSides

@[expose] public section

/-! The left limit on the decreasing side of the likelihood distance. -/
noncomputable section
namespace Zolotarev.Schulz
open Real Set BerryEsseen Bridge
namespace Jump
variable (j : Jump) {p x y : ℝ}
open ProbabilityTheory Filter
open scoped Topology

lemma scale_ge (hp : p ∈ Ico j.s 1) : 1-j.r*j.Y p/2 ≤ j.scale p := by
  have he := j.C_ge hp
  unfold C at he
  linarith only [he]
lemma bigger (hr : j.r ≤ 0) (hp : p ∈ Ico j.s 1) : 1 ≤ j.scale p := by
  linarith only [j.scale_ge hp,mul_nonpos_of_nonpos_of_nonneg hr (j.Ynn hp)]
lemma heavier (hr : j.r ≤ 0) (hp : p ∈ Ico j.s 1) :
    1+j.r^2 ≤ j.weight p := by
  apply le_trans (b := 1+skew p^2)
  · nlinarith only [j.skew_le hp,hr]
  unfold weight
  exact le_mul_of_one_le_right (by positivity) (j.bigger hr hp)

lemma inverse_weight (hp : p ∈ Ico j.s 1) :
    1 ≤ (1+3*j.Y p^2/16)*j.weight p := by
  apply (j.inverse_scale hp).symm.le.trans
  rw [weight,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (j.scale_pos hp).le
  linarith only [sq_nonneg (j.C p-1),j.C_sq hp,sq_nonneg (skew p-j.Y p/4),
    sq_nonneg (j.Y p*skew p)]

lemma V_simple (hp : p ∈ Ico j.s 1) (ht : j.t p ≤ j.Y p) :
    j.V p ≤ j.B*exp (-j.cost p)*(1-j.floor) := by
  exact (j.scaled_left hp).trans (add_le_of_nonpos_right
    (sub_nonpos.mpr (j.H_anti (j.tnn p) ht)))

lemma V_neg (hr : j.r ≤ 0) (hp : p ∈ Ico j.s 1) : j.V p < j.a p := by
  have hf : j.floor = j.A := min_eq_left (by unfold A;linarith only [hr])
  have he : j.B*exp (-j.cost p) < 1 :=
    (mul_le_of_le_one_right j.bp.le (exp_le_one_iff.mpr (neg_nonpos.mpr (j.cost_nn p)))).trans_lt
      j.height_lt
  apply lt_of_le_of_lt (j.V_simple hp (j.t_le_Y hr hp))
  rw [hf]
  apply lt_of_lt_of_le (b := 1-j.A)
  · exact mul_lt_of_lt_one_left (by unfold A;linarith only [hr]) he
  unfold a A
  linarith only [sharp_le (-j.r),mul_le_mul_of_nonneg_left (j.heavier hr hp) κpos.le]

lemma floor_eq (hr : 0 ≤ j.r) : j.floor = 1/2 :=
  min_eq_right (by unfold A;linarith only [hr])

lemma V_pos_slow (hr : 0 ≤ j.r) (hp : p ∈ Ico j.s 1) (ht : j.t p ≤ j.Y p) :
    j.V p ≤ j.half p := by
  apply (j.V_simple hp ht).trans
  rw [j.floor_eq hr,half,exp_neg]
  have hw := j.weight_pos hp
  have he := exp_pos (j.cost p)
  field_simp
  linarith only [j.height_lt,j.inverse_weight hp,
    mul_le_mul_of_nonneg_right (j.positive_growth hr hp) hw.le,
    mul_nonneg (sq_nonneg (j.Y p)) hw.le]

end Jump
end Zolotarev.Schulz
