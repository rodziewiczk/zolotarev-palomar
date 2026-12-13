module

public import Proof.FourteenPrices
public import Proof.FourteenAllowance
public import Proof.FourteenCover
public import Proof.FamilyBridge

@[expose] public section

noncomputable section
namespace Zolotarev.Fourteen

open MeasureTheory Set Real BerryEsseen Match Bridge Phase Seven.Direct
open Grid (model14)

lemma charged : Family.Allowance model14 11 lowConstant := by
  intro μ _ hm hp
  have hh : quadratic model14 (p μ) = penalty (p μ) := by
    norm_num [quadratic,model14,Grid.output,penalty]
    ring
  rw [hh]
  simpa only [show model14.n = 14 from rfl,Nat.cast_ofNat] using allowance_net hm hp

theorem fourteen : BerryEsseen.optimalConstant 14 = Zolotarev.Bridge.CQ 14 := by
  refine Family.finish (m := model14) (d := 11) (k := 3742) rfl (by decide)
    ?_ (by norm_num [lowConstant]) lower14 large_excluded prices charged Grid.cover14
  exact sqrt_le_iff.mpr ⟨by norm_num,by norm_num [model14]⟩

end Zolotarev.Fourteen
