module

public import Proof.DriftWeight
public import Proof.SevenNormalSandwich

@[expose] public section

/-! Gaussian term in a fixed normalization at the original mean. -/
noncomputable section
namespace Zolotarev.Beta
open Set Real MeasureTheory Function BerryEsseen
namespace Bias
variable (b : Bias) {x t n : ℝ}
open Bridge

def Z (n t : ℝ) := -t/√(n*b.T (t/n))

lemma Z_sq (hn : 0 < n) (ht : t/n ∈ b.I) :
    (b.Z n t)^2/2 = n*b.power (t/n) := by
  have hh := b.T_pos ht
  rw [Z,div_pow,sq_sqrt (by positivity),power]
  field_simp

lemma deriv_Z (hn : 0 < n) (ht : t/n ∈ b.I) :
    HasDerivAt (b.Z n) (-(1-t/n*b.tilt (t/n))/√(n*b.T (t/n))) t := by
  have hh := b.T_pos ht
  have hd := ((b.deriv_T (t/n)).comp t ((hasDerivAt_id' t).div_const n)).const_mul n
  have hu : 0 < n*b.T (t/n) := by positivity
  have hs := sqrt_pos.mpr hu
  convert (hasDerivAt_id' t).neg.fun_div (hd.sqrt hu.ne') hs.ne' using 1
  · rfl
  simp only [Function.comp_apply,tilt]
  field_simp
  simp only [Pi.neg_apply,sq_sqrt hu.le]
  ring

lemma normal_term (hn : 0 < n) (ht : t/n ∈ b.I) :
    HasDerivAt (fun z => √(n*b.v)*(normalScale*gaussianCDF (b.Z n z)))
      (-(b.W n (t/n)*(1-t/n*b.tilt (t/n)))) t := by
  have ht' := b.T_pos ht
  convert ((normal_bell (b.Z n t)).comp t (b.deriv_Z hn ht)).const_mul (√(n*b.v)) using 1
  · rfl
  rw [b.Z_sq hn ht,W,sqrt_mul hn.le,sqrt_mul hn.le]
  field_simp

end Bias
end Zolotarev.Beta
