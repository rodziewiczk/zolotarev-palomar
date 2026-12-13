module

public import Proof.SchulzLeft

@[expose] public section

/-! Quadratic margins on the negative side of the centre. -/
noncomputable section
namespace Zolotarev.Schulz
open Real Set BerryEsseen Bridge
namespace Jump
variable (j : Jump) {p x y : ℝ}
open ProbabilityTheory Filter
open scoped Topology

lemma delta_neg (hr : j.r < 0) : j.δ ≤ (1+2*j.r^2)/144 := by
  rw [δ,f,ite_eq_right_iff.mpr (fun h => False.elim (hr.not_ge h))]
  apply max_le
  · linarith only [sq_nonneg (5*j.r+3)]
  · positivity

lemma neg_const (hr : j.r < 0) (hp : p ∈ Ico j.s 1) :
    1/64 < j.half p*j.c-2*j.δ := by
  have hw := j.heavier hr.le hp
  unfold half
  linarith only [mul_le_mul_of_nonneg_right j.c_bounds.1 (j.weight_pos hp).le,hw,
    j.delta_neg hr,sq_nonneg j.r]

lemma neg_linear (hr : j.r < 0) (hp : p ∈ Ico j.s 1) :
    -(j.Y p)/16 ≤ j.half p-j.A-j.c*j.Y p := by
  have hh : -1/16 ≤ -j.r/4-j.c := by
    rw [j.ce]
    linarith only [mul_nonpos_of_nonpos_of_nonneg hr.le
      (show 0 ≤ j.r+12 by linarith only [j.r_bounds.1]),hr]
  unfold half weight A
  linarith only [j.scale_ge hp,hr,mul_nonneg (sq_nonneg (skew p)) (j.scale_pos hp).le,
    mul_le_mul_of_nonneg_right hh (j.Ynn hp)]

def curvature (p : ℝ) := j.weight p/(4*(1-j.r))

lemma curvature_ge (hr : j.r < 0) (hp : p ∈ Ico j.s 1) :
    1/6 ≤ j.curvature p := by
  rw [curvature,le_div_iff₀ (by linarith only [hr])]
  linarith only [j.heavier hr.le hp,sq_nonneg (3*j.r+1)]

lemma neg_secondary (hr : j.r < 0) (hp : p ∈ Ico j.s 1) :
    -1/96 ≤ j.c*j.curvature p-j.δ := by
  have he := j.curvature_ge hr hp
  linarith only [he,j.delta_neg hr,j.r2,
    mul_le_mul_of_nonneg_right j.c_bounds.1 (show 0 ≤ j.curvature p by linarith only [he])]

lemma neg_primary (hr : j.r < 0) (hp : p ∈ Ico j.s 1) :
    1/12 ≤ j.curvature p+skew p*j.scale p/6 := by
  have hu := j.skew_le hp
  have hl := j.skew_bounds hp |>.1
  have he : 1/12 ≤ (1+skew p^2)/(4*(1-j.r))+skew p/6 := by
    rw [← sub_le_iff_le_add,le_div_iff₀ (by linarith only [hr])]
    linarith only [mul_le_mul_of_nonneg_right hu
      (show 0 ≤ 1-2*skew p by linarith only [hu,hr]),
      mul_nonneg (show 0 ≤ 1+skew p by linarith only [hl])
        (show 0 ≤ 2+skew p by linarith only [hl])]
  apply le_trans _ (mul_le_mul_of_nonneg_right he (j.scale_pos hp).le |>.trans
    (le_of_eq (show _ = j.curvature p+skew p*j.scale p/6 by unfold curvature weight;ring)))
  linarith only [j.bigger hr.le hp]

end Jump
end Zolotarev.Schulz
