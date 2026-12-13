module

public import Proof.SchulzVariance

@[expose] public section

/-! Derivatives in the probability parameter. -/
noncomputable section
namespace Zolotarev.Schulz
open Real Set BerryEsseen Bridge
namespace Jump
variable (j : Jump) {p x y : ℝ}
open ProbabilityTheory Filter
open scoped Topology

lemma pq_pos (hp : p ∈ Ico j.s 1) : 0 < p*(1-p) :=
  mul_pos (j.inside hp).1 (sub_pos.mpr hp.2)
lemma scale_var (hp : p ∈ Ico j.s 1) : j.scale p^2*(p*(1-p)) = j.v := by
  have he := j.scale_sq hp
  rw [L,← mul_div_assoc,div_eq_iff j.vp.ne',one_mul] at he
  exact he
lemma scale_deriv (hp : p ∈ Ico j.s 1) :
    HasDerivAt j.scale (-(skew p*j.scale p)/(2*(p*(1-p)))) p := by
  have hl := j.lp (j.inside hp)
  have he := (j.L_deriv p).sqrt hl.ne'
  have hv := j.vp
  have hx := (j.inside hp).1
  have hq := sub_pos.mpr hp.2
  convert (hasDerivAt_const p (1:ℝ)).div he (sqrt_pos.mpr hl).ne' using 1
  · rfl
  · simp only [zero_mul,zero_sub,one_mul,skew,scale,sq_sqrt hl.le]
    unfold L
    field_simp
lemma Y_deriv (hp : p ∈ Ico j.s 1) :
    HasDerivAt j.Y (j.C p/(p*(1-p))) p := by
  have hd := j.scale_pos hp
  have hx := (j.inside hp).1
  have hq := sub_pos.mpr hp.2
  have hv := j.vp
  convert (j.h_deriv p).mul (j.scale_deriv hp) using 1
  · rfl
  · have he := j.inverse_scale hp
    unfold Y at he
    field_simp
    apply mul_right_cancel₀ hd.ne'
    linear_combination 2*j.v*he - 2*j.scale_var hp
lemma C_deriv (hp : p ∈ Ico j.s 1) :
    HasDerivAt j.C (j.Y p/(4*(p*(1-p)))) p := by
  have hx := (j.inside hp).1
  have hq := sub_pos.mpr hp.2
  convert (j.scale_deriv hp).add (((j.Y_deriv hp).const_mul j.r).div_const 2) using 1
  · rfl
  · field_simp
    linarith only [j.skew_scale p]
lemma t2_deriv (hp : p ∈ Ioo j.s 1) :
    HasDerivAt (fun x => j.t x^2) (2*j.Y p/(j.scale p*(p*(1-p)))) p := by
  have hd := j.scale_pos (Ioo_subset_Ico_self hp)
  have ht := j.tp hp
  convert (j.t_deriv hp).pow 2 using 1
  simp only [speed,rate,Y]
  field_simp
  ring

end Jump
end Zolotarev.Schulz
