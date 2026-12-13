module

public import Proof.DriftSpeed

@[expose] public section

/-! The derivative estimate integrates by monotonicity on one interval. -/
noncomputable section
namespace Zolotarev.Beta
open Set Real MeasureTheory Function BerryEsseen
namespace Bias
variable {b : Bias} {k n : ℕ}
def K (b : Bias) := b.L-0.30*b.A+0.045/b.p
def J (b : Bias) := b.K-0.30*b.a*b.main-0.10

namespace Near
variable (h : b.Near)
include h

lemma G_lower (hn : 48 ≤ (n:ℝ)) (hk : k < n) (hp : (n:ℝ)*b.p = k) :
    b.main-b.K/n-0.072/(n:ℝ)^2 ≤ b.G n k 0.30 := by
  have hn' : (0:ℝ) < n := by linarith
  let f (z : ℝ) := b.G n k z - ((b.A*z-z^2/(2*b.p))/n-0.24*z/(n:ℝ)^2)
  have he {t : ℝ} (ht : t ∈ Icc (0:ℝ) 0.30) :
      HasDerivAt f (b.speed n (log (b.height n k)) t - ((b.A-t/b.p)/n-0.24/(n:ℝ)^2)) t := by
    have hu := hasDerivAt_id' t
    convert (b.deriv_G hk hp (h.inside hn ht)).sub
      ((((hu.const_mul b.A).sub ((hu.pow 2).div_const (2*b.p))).div_const (n:ℝ)).sub
        ((hu.const_mul 0.24).div_const ((n:ℝ)^2))) using 1
    norm_num
    ring
  have hm : MonotoneOn f (Icc 0 0.30) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 0.30)
      (fun t ht => (he ht).continuousAt.continuousWithinAt)
      (fun t ht => (he (interior_subset ht)).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    rw [(he (interior_subset ht)).deriv]
    exact sub_nonneg.mpr (h.speed_lower hn (interior_subset ht) (h.height_bound hk hp))
  have hs := hm (left_mem_Icc.mpr (by norm_num)) (right_mem_Icc.mpr (by norm_num)) (by norm_num)
  have hz : 0 ≤ b.A*b.loss-b.main/(360*n)+b.loss/(360*(n:ℝ)^2) := by
    have ha : 0.005 ≤ b.A*b.loss := by nlinarith only [h.coeff.1,h.loss_range.1]
    have hb : b.main/(360*n) ≤ 0.005 := by
      rw [div_le_iff₀ (by positivity)]
      linarith [h.shape.2]
    exact add_nonneg (sub_nonneg.mpr (hb.trans ha))
      (div_nonneg (by linarith [h.loss_range.1]) (by positivity))
  have hv := (le_add_of_nonneg_right (div_nonneg hz (sq_nonneg _))).trans (b.G_zero hk hp)
  unfold f at hs
  unfold K
  linear_combination hv + hs

end Near
end Bias
end Zolotarev.Beta
