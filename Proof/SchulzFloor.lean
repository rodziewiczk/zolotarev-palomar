module

public import Proof.SchulzDecay

@[expose] public section

/-! A one-turn principle. For a constant multiplier the sign of the
derivative can only change from positive to negative. -/
noncomputable section
namespace Zolotarev.Schulz
open Real Set BerryEsseen Bridge
namespace Jump
variable (j : Jump) {p x y : ℝ}
open ProbabilityTheory Filter
open scoped Topology

def low := j.residual (fun _ => j.floor)
def signCut (p : ℝ) := j.G p-j.saving/(j.m*j.t p)

lemma sign_mono : MonotoneOn j.signCut (Ioo j.s 1) := by
  intro x hx y hy hxy
  apply sub_le_sub (j.G_mono hx hy hxy)
  apply div_le_div_of_nonneg_left (j.cp.le.trans j.saving_ge) (mul_pos j.mp (j.tp hx))
  exact mul_le_mul_of_nonneg_left (j.t_mono.monotoneOn
    (Ioo_subset_Ico_self hx) (Ioo_subset_Ico_self hy) hxy) j.mp.le

lemma low_deriv (hp : p ∈ Ioo j.s 1) :
    HasDerivAt j.low (j.mass p*j.speed p*(j.m*j.t p)*(j.floor-j.signCut p)) p := by
  have he := j.residual_deriv hp (hasDerivAt_const (j.t p) j.floor)
  have ht := j.tp hp
  have hm := j.mp
  convert he using 1
  · rfl
  unfold signCut
  field_simp
  ring

lemma low_cont (hp : p ∈ Ico j.s 1) : ContinuousAt j.low p :=
  j.residual_cont continuous_const hp

lemma low_start : 0 ≤ j.low j.s := by
  have hh := gaussianCDF_neg 0
  rw [neg_zero] at hh
  simp only [low,residual,normal,j.t_zero,mul_zero]
  linarith only [hh,j.initial]

lemma low_end : Tendsto j.low (𝓝[<] (1:ℝ)) (𝓝 0) := by
  apply j.residual_lim (f := fun _ => j.floor)
  simpa only [zero_mul] using j.mass_lim.mul_const j.floor

theorem E_lower (hp : p ∈ Ico j.s 1) :
    j.mass p*j.floor ≤ j.cdf p - j.normal p := by
  suffices 0 ≤ j.low p from sub_nonneg.mp this
  rcases hp.1.eq_or_lt with he|hs
  · rw [← he]; exact j.low_start
  have hh : p ∈ Ioo j.s 1 := ⟨hs,hp.2⟩
  rcases le_total (j.signCut p) j.floor with h|h
  · have hi : Ioo j.s p ⊆ Ioo j.s 1 := fun x hx => ⟨hx.1,hx.2.trans hp.2⟩
    have hg : MonotoneOn j.low (Icc j.s p) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        (fun x hx => (j.low_cont ⟨hx.1,hx.2.trans_lt hp.2⟩).continuousWithinAt) ?_ ?_
      · rw [interior_Icc]
        exact fun x hx => (j.low_deriv (hi hx)).differentiableAt.differentiableWithinAt
      rw [interior_Icc]
      intro x hx
      rw [(j.low_deriv (hi hx)).deriv]
      exact mul_nonneg (mul_pos (j.rate_factor (hi hx)) (mul_pos j.mp (j.tp (hi hx)))).le
        (sub_nonneg.mpr ((j.sign_mono (hi hx) hh hx.2.le).trans h))
    exact j.low_start.trans (hg ⟨le_rfl,hs.le⟩ ⟨hs.le,le_rfl⟩ hs.le)
  have hi : Ioo p 1 ⊆ Ioo j.s 1 := fun x hx => ⟨hs.trans hx.1,hx.2⟩
  have hg : AntitoneOn j.low (Ico p 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ico _ _)
      (fun x hx => (j.low_cont ⟨hs.le.trans hx.1,hx.2⟩).continuousWithinAt) ?_ ?_
    · rw [interior_Ico]
      exact fun x hx => (j.low_deriv (hi hx)).differentiableAt.differentiableWithinAt
    rw [interior_Ico]
    intro x hx
    rw [(j.low_deriv (hi hx)).deriv]
    exact mul_nonpos_of_nonneg_of_nonpos
      (mul_pos (j.rate_factor (hi hx)) (mul_pos j.mp (j.tp (hi hx)))).le
      (sub_nonpos.mpr (h.trans (j.sign_mono hh (hi hx) hx.1.le)))
  apply le_of_tendsto j.low_end
  have hr : ∀ᶠ x in 𝓝[<] (1:ℝ), p < x := mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hp.2)
  filter_upwards [hr,j.near_one] with x hx hx'
  exact hg ⟨le_rfl,hp.2⟩ ⟨hx.le,hx'.2⟩ hx.le

end Jump
end Zolotarev.Schulz
