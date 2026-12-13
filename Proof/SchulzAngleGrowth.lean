module

public import Proof.SchulzAngleLog

@[expose] public section

/-! The two terms beyond the logarithm in the entropy estimate. -/
noncomputable section
namespace Zolotarev.Schulz
open Real Set BerryEsseen Bridge

def extra (r H x : ℝ) := 32*r*x^3/(3*H)+16*r^2*x^4/H^2

lemma extra_deriv (r H x : ℝ) :
    HasDerivAt (extra r H) (32*r*x^2*(H+2*r*x)/H^2) x := by
  have he := hasDerivAt_id' x
  convert (((he.pow 3).const_mul (32*r)).div_const (3*H)).add
    (((he.pow 4).const_mul (16*r^2)).div_const (H^2)) using 1
  · rfl
  · by_cases hh : H = 0
    · simp [hh]
    norm_num
    field_simp
    ring

namespace Jump
variable (j : Jump) {p x y : ℝ}

lemma extra_rate (hr : 0 ≤ j.r) (hq : p ∈ Ioo j.s 1)
    {H : ℝ} (hH : Schulz.h (j.X p) ≤ H) :
    4*(j.X p/(Schulz.h (j.X p)*(p*(1-p))))+
      32*j.r*j.X p^2*(H+2*j.r*j.X p)/H^2*(d (j.X p)/(4*(p*(1-p)))) ≤
      8*j.X p/(arc j.r (j.X p)*(p*(1-p)))/2 := by
  have hi := Ioo_subset_Ico_self hq
  have he := (j.inside hi).1
  have hf := sub_pos.mpr hi.2
  have hx := j.Xp hq
  have hh := Schulz.hp (j.X p)
  have ht := hh.trans_le hH
  have ha := arc_pos (j.X_mem hi) j.r_bounds.2.le
  have hu := arc_series (j.X_mem hi) ⟨hr,j.r_bounds.2.le⟩ hH
  have hb : Schulz.h (j.X p)-arc j.r (j.X p) = 2*j.r*j.X p := by unfold arc;ring
  field_simp
  linarith only [mul_le_mul_of_nonneg_left hu (mul_nonneg hr hx.le),
    congrArg (fun z => z*H^2) hb]

lemma angle_growth (hr : 0 ≤ j.r) (hp : p ∈ Ico j.s 1) :
    4*log (j.C p)+extra j.r (Schulz.h (j.X p)) (j.X p) ≤ j.t p^2/2 := by
  let H := Schulz.h (j.X p)
  apply sub_nonneg.mp
  apply j.by_rate (f := fun q => j.t q^2/2-(4*log (j.C q)+extra j.r H (j.X q))) hp
  · simp [j.C_one,j.X_zero,j.t_zero,extra]
  · intro q hq
    have hi : q ∈ Ico j.s 1 := ⟨hq.1,hq.2.trans_lt hp.2⟩
    exact ((j.t2_cont hi).div_const 2).sub (((j.logC_deriv hi).const_mul 4).continuousAt.add
      ((extra_deriv j.r H _).comp q (j.X_deriv hi)).continuousAt)
  intro q hq
  have hh : q ∈ Ioo j.s 1 := ⟨hq.1,hq.2.trans hp.2⟩
  have hi := Ioo_subset_Ico_self hh
  refine ⟨_,((j.arc_rate hh).div_const 2).sub (((j.logC_deriv hi).const_mul 4).add
    ((extra_deriv j.r H _).comp q (j.X_deriv hi))),sub_nonneg.mpr (j.extra_rate hr hh ?_)⟩
  exact add_le_add le_rfl (pow_le_pow_left₀ (j.X_mem hi).1
    (j.X_mono.monotoneOn hi hp hq.2.le) 2)

end Jump
end Zolotarev.Schulz
