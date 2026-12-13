module

public import Proof.SchulzParabola

@[expose] public section

/-! The sign-sensitive lower bound on the displacement. -/
noncomputable section
namespace Zolotarev.Schulz
open Real Set BerryEsseen Bridge
namespace Jump
variable (j : Jump) {p x y : ℝ}
open ProbabilityTheory Filter
open scoped Topology

lemma Y_sq (hp : p ∈ Ico j.s 1) :
    j.v*(p*(1-p))*j.Y p^2 = (p-j.s)^2 := by
  have hv := j.vp
  unfold Y h
  field_simp
  linear_combination (p-j.s)^2*j.scale_var hp

lemma Y_scale (hp : p ∈ Ico j.s 1) :
    p*(1-p)*j.scale p*j.Y p = p-j.s := by
  have hv := j.vp
  unfold Y h
  field_simp
  linear_combination (p-j.s)*j.scale_var hp

lemma KL_ratio (hp : p ∈ Ico j.s 1) :
    j.Y p^2 ≤ j.t p^2*(1-skew p*j.scale p*j.Y p/3) := by
  have he : p*(1-p)*(1-skew p*j.scale p*j.Y p/3) = j.adjusted p := by
    unfold adjusted
    linear_combination -skew p/3*j.Y_scale hp
  apply le_of_mul_le_mul_left _ (mul_pos j.vp (j.pq_pos hp))
  rw [j.Y_sq hp]
  convert j.KL_lower hp using 1
  rw [j.t_sq hp,← he]
  have hv := j.vp
  field_simp

lemma shift_lower (hr : j.r ≤ 0) (hp : p ∈ Ico j.s 1) :
    skew p*j.scale p*j.Y p^2/6 ≤ j.t p-j.Y p := by
  let d := -(skew p*j.scale p*j.Y p)/3
  have hd : 0 ≤ d := by
    exact div_nonneg (neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg ((j.skew_le hp).trans hr) (j.scale_pos hp).le)
      (j.Ynn hp))) (by norm_num)
  have ht : 0 ≤ j.t p := sqrt_nonneg _
  have hh : j.Y p ≤ j.t p*(1+d/2) := by
    apply le_of_sq_le_sq _ (by positivity)
    have he : j.Y p^2 ≤ j.t p^2*(1+d) := by
      unfold d
      linarith only [j.KL_ratio hp]
    linarith only [he,sq_nonneg (j.t p*d)]
  have he := mul_le_mul_of_nonneg_right (j.t_le_Y hr hp) hd
  unfold d at hh he
  linarith only [hh,he]

end Jump
end Zolotarev.Schulz
