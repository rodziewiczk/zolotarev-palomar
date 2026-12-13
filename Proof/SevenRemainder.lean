module

public import Proof.SevenPanels

@[expose] public section

/-!
Directed bounds on the exponential integral remainder at the fixed split.
-/

noncomputable section
namespace Zolotarev.Seven.Grid

open MeasureTheory Set Real Smoothing Frequency FP

variable {k l r x y : ℕ} {b s : ℝ}

lemma tail_le (hl : Dn b l) (hr : Up b r) (ha : 0 < argLo k r) :
    endCost k b ≤ val (last k l r) := by
  let a := (k:ℝ)*scale b^2*τ^2/2
  have he : a = (k:ℝ)*(scale b*τ)^2/2 := by unfold a; ring
  have hd : Dn a (argLo k r) := by
    rw [he]
    have ht : Dn τ 3750000000 := by norm_num [τ,Dn,val,M]
    simpa only [Nat.cast_ofNat,argLo] using
      ((((scale_ge hr).mul ht).square.mulNat k).divNat (show 0<2 by decide))
  have hu : Up a (argHi k l) := by
    rw [he]
    have ht : Up τ 3750000000 := by norm_num [τ,Up,val,M]
    simpa only [Nat.cast_ofNat,argHi] using
      ((((scale_le hl).mul ht).square.mulNat k).divNat (show 0<2 by decide))
  have hp : 0 < a := lt_of_lt_of_le (div_pos (by positivity) mp) hd
  have hw : (1/(a+1))^2 ≤ 1/a := by
    rw [one_div_pow]
    exact one_div_le_one_div_of_le hp (by nlinarith)
  have hc : Up (1/(2*π)) 1592356688 := by
    refine ⟨by positivity,?_⟩
    rw [div_le_iff₀ (by positivity : 0 < 2*π)]
    norm_num [val,M]
    linarith [Real.pi_gt_d2]
  have hq := (hd.inv ha).sub ((hu.add one_up).recip (by positivity)).square hw
  have hh := (hc.mul (hd.decay.mul hq)).2
  rw [one_div_pow] at hh
  unfold endCost
  change exp (-a) * (1/a-1/(a+1)^2) / (2*π) ≤ _
  rw [div_eq_mul_one_div,mul_comm]
  exact hh

end Zolotarev.Seven.Grid
