module

public import Proof.SchulzCubic

@[expose] public section

/-! A rational choice of the slack in the cubic comparison. The only
polynomial signs needed here are on the unit interval in r². -/
noncomputable section
namespace Zolotarev.Schulz
open Real Set BerryEsseen Bridge
namespace Jump
variable (j : Jump) {p x y : ℝ}

def z := 25*j.r/2-2*j.r^2-1
def f := if 0 ≤ j.r then j.z/768 else j.r/60-1/540
def δ := max (-j.f) 0
def η := max j.f 0

lemma δnn : 0 ≤ j.δ := le_max_right _ _
lemma ηnn : 0 ≤ j.η := le_max_right _ _
lemma diff : j.η-j.δ = j.f := by
  unfold η δ
  rcases le_total j.f 0 with h|h
  · rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h)]
    ring
  · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h),sub_zero]

lemma r2 : j.r^2 ≤ 1 := by linarith only [j.decomp,j.vp]

lemma cubic_slack : 0 ≤ j.g-5*j.f ∧ 4*j.c^3 ≤ 27*(j.g-5*j.f)^2 := by
  have hc := j.r2
  have hu := sub_nonneg.mpr hc
  by_cases h : 0 ≤ j.r
  · have hb : 5/768*(1+j.r^2/2) ≤ j.g-5*j.f := by
      rw [g,f,ite_eq_left h,z]
      linarith only [h,sq_nonneg j.r,mul_nonneg (sq_nonneg j.r) (sub_nonneg.mpr j.r_bounds.2.le)]
    refine ⟨le_trans (by positivity) hb,?_⟩
    rw [j.ce]

    linarith only [pow_nonneg hu 3,mul_nonneg (sq_nonneg j.r) (sq_nonneg (1-j.r^2)),mul_nonneg (pow_nonneg (sq_nonneg j.r) 2) hu,pow_nonneg (sq_nonneg j.r) 3,pow_le_pow_left₀ (by positivity) hb 2]
  · have hb : 1/108 ≤ j.g-5*j.f := by
      rw [g,f,ite_eq_right h]
      linarith only [mul_nonpos_of_nonpos_of_nonneg (not_le.mp h).le (sq_nonneg j.r)]
    refine ⟨by linarith,?_⟩
    linarith only [pow_le_pow_left₀ j.cp.le j.c_bounds.2 3,pow_le_pow_left₀ (by norm_num) hb 2]

lemma eta_small : 9*j.η^2 ≤ 4*j.c^3 := by
  rcases le_total j.f 0 with h|h
  · have := j.cp
    rw [η,max_eq_right h];norm_num;positivity
  rw [η,max_eq_left h]
  have hb : 5*j.f ≤ j.g := by linarith only [j.cubic_slack.1]
  have hu := sub_nonneg.mpr j.r2

  have hh := pow_le_pow_left₀ (by positivity) hb 2
  unfold g at hh
  rw [j.ce]
  linarith only [pow_nonneg hu 3,mul_nonneg (sq_nonneg j.r) (sq_nonneg (1-j.r^2)),mul_nonneg (pow_nonneg (sq_nonneg j.r) 2) hu,pow_nonneg (sq_nonneg j.r) 3,hh]

end Jump
end Zolotarev.Schulz
