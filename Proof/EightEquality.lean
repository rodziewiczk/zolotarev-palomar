module

public import Proof.EightPrices
public import Proof.EightAllowance
public import Proof.EightCover
public import Proof.FamilyBridge

@[expose] public section

noncomputable section
namespace Zolotarev.Eight

open MeasureTheory Set Real BerryEsseen Match Bridge Phase Seven.Direct
open Grid (model8)

lemma charged : Family.Allowance model8 5 lowConstant := by
  intro μ _ hm hp
  have hh : quadratic model8 (p μ) = penalty (p μ) := by
    norm_num [quadratic,model8,Grid.output,penalty]
    ring
  rw [hh]
  simpa only [show model8.n = 8 from rfl,Nat.cast_ofNat] using allowance_net hm hp

theorem eight : BerryEsseen.optimalConstant 8 = Zolotarev.Bridge.CQ 8 := by
  refine Family.finish (m := model8) (d := 5) (k := 2829) rfl (by decide)
    ?_ (by norm_num [lowConstant]) lower8 large_excluded prices charged Grid.cover8
  exact sqrt_le_iff.mpr ⟨by norm_num,by norm_num [model8]⟩

end Zolotarev.Eight
