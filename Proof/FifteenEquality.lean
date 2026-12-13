module

public import Proof.FifteenPrices
public import Proof.FifteenAllowance
public import Proof.FifteenCover
public import Proof.FamilyBridge

@[expose] public section

noncomputable section
namespace Zolotarev.Fifteen

open MeasureTheory Set Real BerryEsseen Match Bridge Phase Seven.Direct
open Grid (model15)

lemma charged : Family.Allowance model15 12 lowConstant := by
  intro μ _ hm hp
  have hh : quadratic model15 (p μ) = penalty (p μ) := by
    norm_num [quadratic,model15,Grid.output,penalty]
    ring
  rw [hh]
  simpa only [show model15.n = 15 from rfl,Nat.cast_ofNat] using allowance_net hm hp

theorem fifteen : BerryEsseen.optimalConstant 15 = Zolotarev.Bridge.CQ 15 := by
  refine Family.finish (m := model15) (d := 12) (k := 3873) rfl (by decide)
    ?_ (by norm_num [lowConstant]) lower15 large_excluded prices charged Grid.cover15
  exact sqrt_le_iff.mpr ⟨by norm_num,by norm_num [model15]⟩

end Zolotarev.Fifteen
