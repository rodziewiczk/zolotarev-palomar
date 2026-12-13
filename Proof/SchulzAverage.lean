module

public import Proof.SchulzTrial
public import Proof.SchulzFloor

@[expose] public section

/-! Upper comparison by running the differential inequality backwards
from probability one. -/
noncomputable section
namespace Zolotarev.Schulz
open Real Set BerryEsseen Bridge
namespace Jump
variable (j : Jump) {p x y : ℝ}
open ProbabilityTheory Filter
open scoped Topology

lemma trial_mono (hp : p ∈ Ico j.s 1) :
    MonotoneOn (j.residual (j.trial (j.t p^2))) (Ico p 1) := by
  have hi : Ioo p 1 ⊆ Ioo j.s 1 := fun x hx => ⟨hp.1.trans_lt hx.1,hx.2⟩
  have hf : Continuous (j.trial (j.t p^2)) :=
    continuous_iff_continuousAt.mpr fun t => (j.trial_deriv _ t).continuousAt
  refine monotoneOn_of_deriv_nonneg (convex_Ico _ _)
    (fun x hx => (j.residual_cont hf ⟨hp.1.trans hx.1,hx.2⟩).continuousWithinAt) ?_ ?_
  · rw [interior_Ico]
    exact fun x hx => (j.residual_deriv (hi hx)
      (j.trial_deriv _ _)).differentiableAt.differentiableWithinAt
  rw [interior_Ico]
  intro x hx
  rw [(j.residual_deriv (hi hx) (j.trial_deriv _ _)).deriv]
  apply mul_nonneg (j.rate_factor (hi hx)).le
  apply j.trial_sign (hi hx)
  exact ⟨sq_nonneg _,pow_le_pow_left₀ (sqrt_nonneg _)
    (j.t_mono.monotoneOn hp (Ioo_subset_Ico_self (hi hx)) hx.1.le) _⟩

def top (p : ℝ) :=
  j.A+j.c*j.t p+j.δ*(j.t p^2+2/j.m)-j.η*(2/(j.m+4*j.c))

theorem E_upper (hp : p ∈ Ico j.s 1) :
    j.cdf p - j.normal p ≤ j.mass p*j.top p := by
  have he : j.residual (j.trial (j.t p^2)) p ≤ 0 := by
    apply ge_of_tendsto (j.trial_lim (j.t p^2))
    have hr : ∀ᶠ x in 𝓝[<] (1:ℝ), p < x := mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hp.2)
    filter_upwards [hr,j.near_one] with x hx hx'
    exact j.trial_mono hp ⟨le_rfl,hp.2⟩ ⟨hx.le,hx'.2⟩ hx.le
  rw [residual,trial,sub_self,j.F_zero] at he
  exact sub_nonpos.mp he

end Jump
end Zolotarev.Schulz
