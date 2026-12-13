module

public import Proof.TwelvePrices
public import Proof.TwelveAllowance
public import Proof.TwelveCover
public import Proof.FamilyBridge

@[expose] public section

noncomputable section
namespace Zolotarev.Twelve

open MeasureTheory Set Real BerryEsseen Match Bridge Phase Seven.Direct
open Grid (model12)

lemma charged : Family.Allowance model12 9 lowConstant := by
  intro μ _ hm hp
  have hh : quadratic model12 (p μ) = penalty (p μ) := by
    norm_num [quadratic,model12,Grid.output,penalty]
    ring
  rw [hh]
  simpa only [show model12.n = 12 from rfl,Nat.cast_ofNat] using allowance_net hm hp

theorem twelve : BerryEsseen.optimalConstant 12 = Zolotarev.Bridge.CQ 12 := by
  refine Family.finish (m := model12) (d := 9) (k := 3465) rfl (by decide)
    ?_ (by norm_num [lowConstant]) lower12 large_excluded prices charged Grid.cover12
  exact sqrt_le_iff.mpr ⟨by norm_num,by norm_num [model12]⟩

end Zolotarev.Twelve
