module

public import Proof.SchulzBernstein
public import Proof.SchulzLeftTail
public import Proof.SchulzNoncritical

@[expose] public section

/-! The critical half of the interior jump bound. -/
noncomputable section
namespace Zolotarev.Schulz
open Real Set BerryEsseen Bridge
namespace Jump
variable (j : Jump) {p x y : ℝ}
open ProbabilityTheory Filter
open scoped Topology

lemma exp_main (hr : 0 ≤ j.r) (hp : p ∈ Ico j.s 1) :
    j.m*base j.r (j.X p)*(d (j.X p)^2+4*j.m*j.X p^2*liftTerm j.r (j.X p)) +
      reserved j.r (j.X p)*(1+(4+2*j.r)*j.m*j.X p^2) ≤
    j.m*d (j.X p)^3*(j.a p*(1+j.c/j.m)*exp (j.cost p)) := by
  have hm := j.mp
  have hc := j.cp
  have hx := j.X_mem hp
  have hn := base_nn ⟨hr,j.r_bounds.2.le⟩ hx
  have hg := reserved_nn ⟨hr,j.r_bounds.2.le⟩ hx
  have hot : 0 ≤ d (j.X p)^2*exp (j.cost p) := by positivity
  have he := mul_le_mul_of_nonneg_left (j.exp_angle hr hp) (mul_nonneg hm.le hn)
  have hf := mul_le_mul_of_nonneg_left (j.exp_rough hr hp) hg
  have hi := mul_le_mul_of_nonneg_right (j.reserved_le hr hp) hot
  have ht := mul_le_mul_of_nonneg_right (j.base_le hp)
    (mul_nonneg (add_pos hm hc).le hot)
  have hh : j.m*(1+j.c/j.m) = j.m+j.c := by
    rw [mul_add,mul_one,mul_div_cancel₀ _ hm.ne']
  linarith only [he,hf,hi,ht,congrArg (fun z => z*d (j.X p)^3*j.a p*exp (j.cost p)) hh]

lemma shift_main (hr : 0 ≤ j.r) (hp : p ∈ Ico j.s 1) :
    4*j.m^2*j.X p^2*d (j.X p)^2*(d (j.X p)*turn j.r (j.X p)-j.X p) ≤
      j.m*d (j.X p)^3*(j.m*(j.t p-j.Y p)) := by
  have hd := dp (j.X_mem hp)
  have he := mul_le_mul_of_nonneg_left (j.t_angle hr hp)
    (show 0 ≤ j.m^2*d (j.X p)^3 by positivity)
  have hh := congrArg (fun z => j.m^2*d (j.X p)^2*z) (j.Y_shape hp)
  unfold d at he hh ⊢
  linarith only [he,hh]

lemma master_le (hr : 0 ≤ j.r) (hp : p ∈ Ico j.s 1) :
    master j.r (j.X p) j.m ≤ j.m*d (j.X p)^3*j.margin p := by
  have hm := j.mp
  have he := j.exp_main hr hp
  have hf := j.shift_main hr hp
  unfold master margin
  rw [← j.ce,show centre j.r = j.A from rfl,show (9*j.r-1-j.r^2)/384 = j.credit from rfl,
    show (1-j.r^2)/768 = j.fee from rfl]
  have hg : j.m*(j.credit/j.m) = j.credit := mul_div_cancel₀ _ hm.ne'
  have hu := congrArg (fun z => z*(j.m*d (j.X p)^2*j.c)) (j.Y_shape hp)
  have hv := congrArg (fun z => z^2*(j.m*d (j.X p)*j.fee)) (j.Y_shape hp)
  linarith only [he,hf,hu,hv,congrArg (fun z => z*d (j.X p)^3) hg]

theorem U_positive (hr : 0 ≤ j.r) (hp : p ∈ Ico j.s 1) : j.U p < j.a p := by
  apply j.U_of_margin hr hp
  have hh := (master_pos ⟨hr,j.r_bounds.2⟩ (j.X_mem hp) j.m).trans_le (j.master_le hr hp)
  exact pos_of_mul_pos_right hh (mul_pos j.mp (pow_pos (dp (j.X_mem hp)) 3)).le

theorem interior_strict (hp : p ∈ Ico j.s 1) : j.U p < j.a p ∧ j.V p < j.a p := by
  refine ⟨?_,j.left_strict hp⟩
  rcases lt_or_ge j.r 0 with hr|hr
  · exact j.U_negative hr hp
  · exact j.U_positive hr hp

end Jump
end Zolotarev.Schulz
