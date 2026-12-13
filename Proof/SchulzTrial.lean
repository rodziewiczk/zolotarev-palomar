module

public import Proof.SchulzPrimitive

@[expose] public section

/-! A comparison function for each starting likelihood distance. -/
noncomputable section
namespace Zolotarev.Schulz
open Real Set BerryEsseen Bridge
namespace Jump
variable (j : Jump) {p x y : ℝ}
open ProbabilityTheory Filter
open scoped Topology

def trial (a t : ℝ) :=
  j.A+j.c*t+j.δ*(t^2+2/j.m)-j.η*j.F (t^2-a)
def dTrial (a t : ℝ) := j.c+2*t*(j.δ-j.η*j.dF (t^2-a))

lemma trial_deriv (a t : ℝ) : HasDerivAt (j.trial a) (j.dTrial a t) t := by
  have he := hasDerivAt_id' t
  have hq := he.pow 2
  convert ((((he.const_mul j.c).const_add j.A).add
    ((hq.add_const (2/j.m)).const_mul j.δ)).sub
    (((j.F_deriv _).comp t (hq.sub_const a)).const_mul j.η)) using 1
  · rfl
  · simp only [Pi.pow_apply]
    unfold dTrial
    ring

lemma trial_sign (hp : p ∈ Ioo j.s 1) {a : ℝ} (ha : a ∈ Icc 0 (j.t p^2)) :
    0 ≤ j.m*j.t p*(j.trial a (j.t p)-j.G p)+j.saving-j.dTrial a (j.t p) := by
  have hm := j.mp
  have ht := j.tp hp
  have hh := j.F_le (sub_nonneg.mpr ha.2) (sub_le_self _ ha.1)
  have he := j.G_upper hp
  unfold corr at he
  have h₁ := mul_le_mul_of_nonneg_left he (mul_pos hm ht).le
  have h₂ := mul_le_mul_of_nonneg_left hh (mul_nonneg (mul_pos hm ht).le j.ηnn)
  unfold trial dTrial
  linear_combination (norm := (field_simp; ring_nf; exact le_rfl)) h₁ + h₂ + j.saving_ge

lemma trial_lim (a : ℝ) :
    Tendsto (j.residual (j.trial a)) (𝓝[<] (1:ℝ)) (𝓝 0) := by
  apply j.residual_lim
  have h₂ : Tendsto (fun p => j.mass p*j.t p^2) (𝓝[<] (1:ℝ)) (𝓝 0) := by
    simpa only [pow_one] using j.even_lim 1
  have hh := (((j.mass_lim.mul_const j.A).add (j.linear_lim.mul_const j.c)).add
    ((h₂.add (j.mass_lim.mul_const (2/j.m))).const_mul j.δ)).sub
    ((((j.mass_lim.mul_const (2/j.m)).add (h₂.sub (j.mass_lim.mul_const a))).div_const j.stretch).sub
      (((((j.even_lim 2).sub (h₂.mul_const (2*a))).add (j.mass_lim.mul_const (a^2))).const_mul j.c).div_const
        (j.stretch^2)) |>.const_mul j.η)
  simp only [zero_mul,mul_zero,zero_add,sub_zero,zero_div] at hh
  refine hh.congr' (Eventually.of_forall (fun p => ?_))
  unfold trial F
  ring

end Jump
end Zolotarev.Schulz
