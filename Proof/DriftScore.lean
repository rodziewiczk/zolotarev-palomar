module

public import Proof.DriftNormal
public import Proof.SevenLower

@[expose] public section

/-! Displaced binomial CDF with the scale fixed at t=0. -/
noncomputable section
namespace Zolotarev.Beta
open Set Real MeasureTheory Function BerryEsseen
namespace Bias
variable (b : Bias) {n k : ℕ} {t : ℝ}
open Bridge

def cdf (n k : ℕ) (t : ℝ) :=
  ∑ j ∈ Finset.range (k+1), bernoulliSumMass (b.p+t/n) n j

def G (n k : ℕ) (t : ℝ) := √(2*π)*√((n:ℝ)*b.v)*b.cdf n k t -
  √((n:ℝ)*b.v)*(normalScale*gaussianCDF (b.Z n t))

def speed (n s t : ℝ) :=
  b.W n (t/n)*(1-t/n*b.tilt (t/n)-exp (s+b.changeLog n (t/n)))

lemma cdf_deriv (hk : k < n) (hp : (n:ℝ)*b.p = k) (ht : t/n ∈ b.I) :
    HasDerivAt (b.cdf n k) (-(bernoulliSumMass b.p n k * b.density n (t/n))) t := by
  have hn : (0:ℝ) < n := Nat.cast_pos.mpr (by omega)
  convert (hasDerivAt_sum_bernoulliSumMass hk (b.p+t/n)).comp t
    (((hasDerivAt_id' t).div_const (n:ℝ)).const_add b.p) using 1
  · rfl
  rw [b.weighted hk hp ht]
  field_simp

lemma deriv_G (hk : k < n) (hp : (n:ℝ)*b.p = k) (ht : t/n ∈ b.I) :
    HasDerivAt (b.G n k) (b.speed n (log (b.height n k)) t) t := by
  have hn : (0:ℝ) < n := Nat.cast_pos.mpr (by omega)
  convert ((b.cdf_deriv hk hp ht).const_mul (√(2*π)*√((n:ℝ)*b.v))).sub (b.normal_term hn ht) using 1
  · rfl
  rw [speed,exp_add,exp_log (b.height_pos hk),← b.factor ht,height]
  ring

lemma G_zero (hk : k < n) (hp : (n:ℝ)*b.p = k) :
    b.main-b.L/n + (b.A*b.loss-b.main/(360*n)+b.loss/(360*(n:ℝ)^2))/(n:ℝ)^2 ≤ b.G n k 0 := by
  apply (b.initial_lower hk hp).trans
  simp only [G,cdf,Z,zero_div,neg_zero,add_zero,Seven.Direct.cdf_half,normalScale]
  exact le_of_eq (by ring)

lemma G_test (hk : k < n) (hp : (n:ℝ)*b.p = k) (ht : t/n ∈ b.I) :
    √(b.T (t/n))/√b.v * b.G n k t ≤ normalScale * CQ n * (1-2*b.T (t/n)) := by
  have hn : 0 < n := by omega
  have hm : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have hy : b.p+t/n ∈ Ioo (0:ℝ) 1 := ⟨by linarith [ht.1],by linarith [ht.2,b.sum]⟩
  have hs := binary_scaled hy n (bernoulliSumAtom (b.p+t/n) n k)
  rw [closedCDF_standardizedBernoulli_sum _ hy n hn k hk.le,bernoulliSumAtom,
    show (k:ℝ)-n*(b.p+t/n) = -t by rw [← hp];field_simp;ring,
    show 1-(b.p+t/n) = b.q-t/n by linarith [b.sum],
    mul_assoc 2 (b.p+t/n)] at hs
  change √((n:ℝ)*b.T (t/n))*(b.cdf n k t-gaussianCDF (b.Z n t)) ≤ CQ n*(1-2*b.T (t/n)) at hs
  rw [mul_assoc normalScale]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hs normalScale_pos.le)
  have := b.vpos
  rw [G,sqrt_mul hm.le,sqrt_mul hm.le,normalScale]
  field_simp

end Bias
end Zolotarev.Beta
