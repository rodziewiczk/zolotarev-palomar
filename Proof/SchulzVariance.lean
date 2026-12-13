module

public import Proof.SchulzAverage

@[expose] public section

/-! Variance coordinates at a jump. We write scale for the ratio of
the standard deviations at the centre and the new probability. -/
noncomputable section
namespace Zolotarev.Schulz
open Real Set BerryEsseen Bridge
namespace Jump
variable (j : Jump) {p x y : ℝ}
open ProbabilityTheory Filter
open scoped Topology

def scale (p : ℝ) := 1/√(j.L p)
def Y (p : ℝ) := j.h p*j.scale p
def C (p : ℝ) := j.scale p+j.r*j.Y p/2
def skew (p : ℝ) := 1-2*p

lemma scale_pos (hp : p ∈ Ico j.s 1) : 0 < j.scale p :=
  one_div_pos.mpr (sqrt_pos.mpr (j.lp (j.inside hp)))
lemma scale_sq (hp : p ∈ Ico j.s 1) : j.scale p^2*j.L p = 1 := by
  have hh := j.lp (j.inside hp)
  rw [scale,div_pow,sq_sqrt hh.le,one_pow]
  field_simp
lemma Ynn (hp : p ∈ Ico j.s 1) : 0 ≤ j.Y p :=
  mul_nonneg (div_nonneg (sub_nonneg.mpr hp.1) j.vp.le) (j.scale_pos hp).le
lemma Yp (hp : p ∈ Ioo j.s 1) : 0 < j.Y p :=
  mul_pos (j.hp hp) (j.scale_pos (Ioo_subset_Ico_self hp))
lemma Y_zero : j.Y j.s = 0 := by simp [Y,h]
lemma scale_one : j.scale j.s = 1 := by
  simp [scale,L,j.comp,show j.s*j.w = j.v from rfl,j.vp.ne']
lemma C_one : j.C j.s = 1 := by simp [C,j.scale_one,j.Y_zero]

lemma skew_eq (p : ℝ) : skew p = j.r-2*j.v*j.h p := by
  have hv := j.vp
  unfold skew h
  field_simp
  unfold r
  linear_combination -j.sum
lemma skew_bounds (hp : p ∈ Ico j.s 1) : skew p ∈ Ioo (-1:ℝ) 1 := by
  unfold skew
  constructor <;> linarith only [(j.inside hp).1,hp.2]
lemma skew_le (hp : p ∈ Ico j.s 1) : skew p ≤ j.r := by
  unfold skew r
  linarith only [hp.1,j.sum]
lemma C_pos (hp : p ∈ Ico j.s 1) : 0 < j.C p := by
  have hg := j.lp (j.inside hp)
  rw [j.L_eq] at hg
  have hh : 0 < 1+j.r*j.h p/2 := by
    linarith only [hg,mul_nonneg j.vp.le (sq_nonneg (j.h p))]
  unfold C Y
  linarith only [mul_pos (j.scale_pos hp) hh]
lemma C_sq (hp : p ∈ Ico j.s 1) : j.C p^2 = 1+j.Y p^2/4 := by
  have hd := j.scale_sq hp
  rw [j.L_eq] at hd
  unfold C Y
  linear_combination hd + (j.h p*j.scale p)^2/4*j.decomp
lemma C_ge (hp : p ∈ Ico j.s 1) : 1 ≤ j.C p := by
  nlinarith only [j.C_pos hp,j.C_sq hp,sq_nonneg (j.Y p)]
lemma C_half (hp : p ∈ Ico j.s 1) : j.Y p/2 < j.C p := by
  nlinarith only [j.C_sq hp,j.C_pos hp,j.Ynn hp]
lemma skew_scale (p : ℝ) : skew p*j.scale p = j.r*j.C p-j.Y p/2 := by
  rw [j.skew_eq]
  unfold C Y
  linear_combination -j.h p*j.scale p/2*j.decomp
lemma inverse_scale (hp : p ∈ Ico j.s 1) :
    (j.C p+skew p*j.Y p/2)*j.scale p = 1 := by
  have he : j.C p^2-j.Y p^2/4 = 1 := by linarith only [j.C_sq hp]
  rw [← he]
  have hg := j.skew_scale p
  unfold C at hg ⊢
  linear_combination j.Y p/2*hg

end Jump
end Zolotarev.Schulz
