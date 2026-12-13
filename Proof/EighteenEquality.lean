module

public import Proof.EighteenPrices
public import Proof.EighteenAllowance
public import Proof.EighteenCover
public import Proof.FamilyBridge

@[expose] public section

noncomputable section
namespace Zolotarev.Eighteen

open MeasureTheory Set Real BerryEsseen Match Bridge Phase Seven.Direct
open Grid (model18)

lemma charged : Family.Allowance model18 15 lowConstant := by
  intro μ _ hm hp
  have hh : quadratic model18 (p μ) = penalty (p μ) := by
    norm_num [quadratic,model18,Grid.output,penalty]
    ring
  rw [hh]
  simpa only [show model18.n = 18 from rfl,Nat.cast_ofNat] using allowance_net hm hp

theorem eighteen : BerryEsseen.optimalConstant 18 = Zolotarev.Bridge.CQ 18 := by
  refine Family.finish (m := model18) (d := 15) (k := 4243) rfl (by decide)
    ?_ (by norm_num [lowConstant]) lower18 large_excluded prices charged Grid.cover18
  exact sqrt_le_iff.mpr ⟨by norm_num,by norm_num [model18]⟩

end Zolotarev.Eighteen
