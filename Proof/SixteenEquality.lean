module

public import Proof.SixteenPrices
public import Proof.SixteenAllowance
public import Proof.SixteenCover
public import Proof.FamilyBridge

@[expose] public section

noncomputable section
namespace Zolotarev.Sixteen

open MeasureTheory Set Real BerryEsseen Match Bridge Phase Seven.Direct
open Grid (model16)

lemma charged : Family.Allowance model16 13 lowConstant := by
  intro μ _ hm hp
  have hh : quadratic model16 (p μ) = penalty (p μ) := by
    norm_num [quadratic,model16,Grid.output,penalty]
    ring
  rw [hh]
  simpa only [show model16.n = 16 from rfl,Nat.cast_ofNat] using allowance_net hm hp

theorem sixteen : BerryEsseen.optimalConstant 16 = Zolotarev.Bridge.CQ 16 := by
  refine Family.finish (m := model16) (d := 13) (k := 4000) rfl (by decide)
    ?_ (by norm_num [lowConstant]) lower16 large_excluded prices charged Grid.cover16
  exact sqrt_le_iff.mpr ⟨by norm_num,by norm_num [model16]⟩

end Zolotarev.Sixteen
