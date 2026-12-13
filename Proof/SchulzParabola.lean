module

public import Proof.SchulzGrowth

@[expose] public section

/-! A rational lower bound on binary relative entropy. The adjusted
variance matches the cubic term at the centre. -/
noncomputable section
namespace Zolotarev.Schulz
open Real Set BerryEsseen Bridge
namespace Jump
variable (j : Jump) {p x y : ℝ}
open ProbabilityTheory Filter
open scoped Topology

def adjusted (p : ℝ) := p*(1-p)-skew p*(p-j.s)/3

lemma adjusted_pos (hp : p ∈ Ico j.s 1) : 0 < j.adjusted p := by
  have he : 3*j.adjusted p = 2*(p*(1-p))+(p-j.s)^2+j.v := by
    unfold adjusted skew v
    rw [← j.comp]
    ring
  linarith only [he,j.pq_pos hp,j.vp,sq_nonneg (p-j.s)]

lemma adjusted_deriv (p : ℝ) :
    HasDerivAt j.adjusted (2*(skew p+(p-j.s))/3) p := by
  have he := hasDerivAt_id' p
  convert (he.mul (he.const_sub 1)).sub
    (((((he.const_mul 2).const_sub 1).mul (he.sub_const j.s))).div_const 3) using 1
  · rfl
  · unfold skew
    ring

def remKL (p : ℝ) := 2*j.K p-(p-j.s)^2/j.adjusted p

lemma rem_deriv (hp : p ∈ Ico j.s 1) :
    HasDerivAt j.remKL
      (2*(p-j.s)^3*(skew p^2+3*(p*(1-p)))/(9*(p*(1-p))*j.adjusted p^2)) p := by
  have ha := j.adjusted_pos hp
  have hx := (j.inside hp).1
  have hq := sub_pos.mpr hp.2
  convert ((j.K_deriv (j.inside hp)).const_mul 2).sub
    ((((hasDerivAt_id' p).sub_const j.s).pow 2).div (j.adjusted_deriv p) ha.ne') using 1
  · rfl
  · simp only [Pi.pow_apply]
    field_simp
    unfold adjusted
    ring

lemma KL_lower (hp : p ∈ Ico j.s 1) :
    (p-j.s)^2 ≤ 2*j.K p*j.adjusted p := by
  rw [← div_le_iff₀ (j.adjusted_pos hp)]
  apply sub_nonneg.mp
  apply j.by_rate (f := j.remKL) hp
  · simp [remKL,j.K_zero]
  · intro q hq
    exact (j.rem_deriv ⟨hq.1,hq.2.trans_lt hp.2⟩).continuousAt
  intro q hq
  have hi : q ∈ Ico j.s 1 := ⟨hq.1.le,hq.2.trans hp.2⟩
  have ha := j.adjusted_pos hi
  have hv := j.pq_pos hi
  have hd := sub_pos.mpr hq.1
  exact ⟨_,j.rem_deriv hi,by positivity⟩

end Jump
end Zolotarev.Schulz
