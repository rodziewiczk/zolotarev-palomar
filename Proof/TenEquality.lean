module

public import Proof.TenPrices
public import Proof.TenAllowance
public import Proof.TenCover
public import Proof.FamilyBridge

@[expose] public section

noncomputable section
namespace Zolotarev.Ten

open MeasureTheory Set Real BerryEsseen Match Bridge Phase Seven.Direct
open Grid (model10)

lemma charged : Family.Allowance model10 7 lowConstant := by
  intro μ _ hm hp
  have hh : quadratic model10 (p μ) = penalty (p μ) := by
    norm_num [quadratic,model10,Grid.output,penalty]
    ring
  rw [hh]
  simpa only [show model10.n = 10 from rfl,Nat.cast_ofNat] using allowance_net hm hp

theorem ten : BerryEsseen.optimalConstant 10 = Zolotarev.Bridge.CQ 10 := by
  refine Family.finish (m := model10) (d := 7) (k := 3163) rfl (by decide)
    ?_ (by norm_num [lowConstant]) lower10 large_excluded prices charged Grid.cover10
  exact sqrt_le_iff.mpr ⟨by norm_num,by norm_num [model10]⟩

end Zolotarev.Ten
