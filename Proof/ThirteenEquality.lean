module

public import Proof.ThirteenPrices
public import Proof.ThirteenAllowance
public import Proof.ThirteenCover
public import Proof.FamilyBridge

@[expose] public section

noncomputable section
namespace Zolotarev.Thirteen

open MeasureTheory Set Real BerryEsseen Match Bridge Phase Seven.Direct
open Grid (model13)

lemma charged : Family.Allowance model13 10 lowConstant := by
  intro μ _ hm hp
  have hh : quadratic model13 (p μ) = penalty (p μ) := by
    norm_num [quadratic,model13,Grid.output,penalty]
    ring
  rw [hh]
  simpa only [show model13.n = 13 from rfl,Nat.cast_ofNat] using allowance_net hm hp

theorem thirteen : BerryEsseen.optimalConstant 13 = Zolotarev.Bridge.CQ 13 := by
  refine Family.finish (m := model13) (d := 10) (k := 3606) rfl (by decide)
    ?_ (by norm_num [lowConstant]) lower13 large_excluded prices charged Grid.cover13
  exact sqrt_le_iff.mpr ⟨by norm_num,by norm_num [model13]⟩

end Zolotarev.Thirteen
