module

public import Proof.SchulzLeft

@[expose] public section

/-! When the likelihood distance exceeds the standardized displacement,
use the largest density on the intervening interval. -/
noncomputable section
namespace Zolotarev.Schulz
open Real Set BerryEsseen Bridge
namespace Jump
variable (j : Jump) {p x y : ℝ}
open ProbabilityTheory Filter
open scoped Topology

lemma left_product (hr₀ : 0 ≤ j.r) {z : ℝ} (hz : 0 ≤ z) :
    (1+3*z/(8*j.m))*(j.B+2*j.r*z/3) ≤ exp z := by
  have hm := j.mp
  have hr := j.r_bounds.2.le
  have hb : j.m*j.B ≤ j.m-1/24 := by
    apply (mul_le_mul_of_nonneg_left j.height_linear hm.le).trans
    exact le_of_eq (by field_simp)
  have hl : 3*j.B/8+2*j.r*j.m/3 ≤ j.m+1/24 := by
    linarith only [mul_le_mul_of_nonneg_right j.mr
      (show 0 ≤ 1-2*j.r/3 by linarith only [hr]),j.height_lt,mul_le_mul_of_nonneg_right hr hr₀,hr]
  have hq : j.r ≤ j.m := by linarith only [hr,j.mr]
  apply le_trans _ (exp2 hz)
  apply le_of_mul_le_mul_left _ hm
  rw [show j.m*((1+3*z/(8*j.m))*(j.B+2*j.r*z/3)) =
    j.m*j.B+(3*j.B/8+2*j.r*j.m/3)*z+j.r/4*z^2 by field_simp;ring]
  linarith only [hb,mul_le_mul_of_nonneg_right hl hz,
    mul_le_mul_of_nonneg_right hq (sq_nonneg z),
    mul_le_mul_of_nonneg_right j.mf (sq_nonneg z),sq_nonneg (z-1/2),sq_nonneg z]

lemma V_fast_aux (hr : 0 ≤ j.r) (hp : p ∈ Ico j.s 1) (ht : j.Y p ≤ j.t p) :
    j.V p ≤ (j.B+2*j.r*(j.m*j.Y p^2/2)/3)*exp (-(j.m*j.Y p^2/2))/2 := by
  have hg := j.scaled_left hp
  rw [j.floor_eq hr] at hg
  have hh := j.H_tangent (j.Ynn hp) (j.tnn p)
  unfold fall at hh
  have he : exp (-j.cost p) ≤ exp (-(j.m*j.Y p^2/2)) := by
    apply exp_le_exp.mpr
    unfold cost
    linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (j.Ynn hp) ht 2) j.mp.le]
  linarith only [hg,hh,mul_le_mul_of_nonneg_left he j.bp.le,
    mul_le_mul_of_nonneg_left (j.shift_upper hr hp)
      (mul_pos j.mp (exp_pos (-(j.m*j.Y p^2/2)))).le]

lemma V_pos_fast (hr : 0 ≤ j.r) (hp : p ∈ Ico j.s 1) (ht : j.Y p ≤ j.t p) :
    j.V p ≤ j.half p := by
  let z := j.m*j.Y p^2/2
  have hm := j.mp
  have hz : 0 ≤ z := by unfold z;positivity
  have he := j.left_product hr hz
  rw [show 1+3*z/(8*j.m) = 1+3*j.Y p^2/16 by unfold z;field_simp;ring] at he
  apply (j.V_fast_aux hr hp ht).trans
  change (j.B+2*j.r*z/3)*exp (-z)/2 ≤ j.weight p/2
  rw [exp_neg,← div_eq_mul_inv,div_le_div_iff_of_pos_right (by norm_num),div_le_iff₀ (exp_pos _)]
  have hb := j.bp
  linarith only [mul_le_mul_of_nonneg_right he (j.weight_pos hp).le,
    mul_le_mul_of_nonneg_right (j.inverse_weight hp) (show 0 ≤ j.B+2*j.r*z/3 by positivity)]

theorem left_strict (hp : p ∈ Ico j.s 1) : j.V p < j.a p := by
  rcases le_total j.r 0 with hr|hr
  · exact j.V_neg hr hp
  apply lt_of_le_of_lt _ (j.half_lt hp)
  rcases le_total (j.t p) (j.Y p) with ht|ht
  · exact j.V_pos_slow hr hp ht
  · exact j.V_pos_fast hr hp ht

end Jump
end Zolotarev.Schulz
