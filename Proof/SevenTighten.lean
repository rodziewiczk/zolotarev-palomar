module

public import Proof.SevenPhase

@[expose] public section

/-!
The numeric input of the seven-summand certificate implies localization
as soon as the projection upper bound and the Fourier lower bounds hold.
-/

noncomputable section
namespace Zolotarev.Seven

open Real Set

structure Upper (p u γ U : ℝ) : Prop where
  domain : p ∈ Icc (14/100:ℝ) (86/100)
  radius : γ^2 * denom ≤ raw p 0 - 10000
  positive : 0 ≤ U
  poly : Envelope p u γ U

variable {p u γ U N : ℝ}

namespace Upper
variable (h : Upper p u γ U)
include h

lemma base : viable p u γ 0 := h.poly.test h.domain (by decide) h.positive

theorem coarse : (0.34 < p ∧ p < 0.471) ∧ (0 < u ∧ u < 0.57) ∧ U < 0.03302 := by
  obtain ⟨hp,hu,h₁,_⟩ := (certificate p u γ h.domain h.radius).2 h.base
  refine ⟨⟨by linarith [hp.1],by linarith [hp.2]⟩,⟨by linarith [hu.1],by linarith [hu.2]⟩,?_⟩
  exact lt_of_not_ge (fun he => h₁ (h.poly.test h.domain (by decide) he))

theorem tight (hn : 0 ≤ N) (hf : PhaseBound U N (7*p-u)) :
    0.42 < p ∧ p < 0.471 ∧ 0 < u ∧ u < 0.55 ∧ N < 0.11 := by
  obtain ⟨hp,hu,_,h₂,h₃,h₄,h₅⟩ := (certificate p u γ h.domain h.radius).2 h.base
  obtain ⟨j,hj⟩ := near_phase (hf.small h.coarse.2.2)
  have he := hf.tangent (by norm_num : (0:ℝ) ≤ 0.0175)
  have hl := mul_le_mul_of_nonneg_left (neg_le_abs ((j:ℝ)-(7*p-u))) (by norm_num : (0:ℝ) ≤ 5.75)
  have hr := mul_le_mul_of_nonneg_left (le_abs_self ((j:ℝ)-(7*p-u))) (by norm_num : (0:ℝ) ≤ 5.75)
  have hc : j = 3 := by
    by_contra hbad
    rcases (show j ≤ 2 ∨ 4 ≤ j by omega) with hb|hb
    · have hq : (j:ℝ) ≤ 2 := by exact_mod_cast hb
      apply h₂
      refine h.poly.test h.domain (by decide) ?_
      rw [price,affine]
      linarith only [he,hl,hj,hq,hn]
    · have hq : (4:ℝ) ≤ j := by exact_mod_cast hb
      apply h₃
      refine h.poly.test h.domain (by decide) ?_
      rw [price,affine]
      linarith only [he,hr,hj,hq,hn]
  have hq : (j:ℝ) = 3 := by exact_mod_cast hc
  have hb : price p u 4 ≤ U := by
    rw [price,affine]
    linarith only [he,hr,hj,hq,hn]
  have hx := h₄ (h.poly.test h.domain (by decide) hb)
  refine ⟨by linarith [hx.1],by linarith [hp.2],hu.1,by linarith [hx.2],?_⟩
  by_contra! hbad
  apply h₅
  refine h.poly.test h.domain (by decide) ?_
  rw [price,affine]
  linarith only [he,hr,hj,hq,hbad]

end Upper
end Zolotarev.Seven
