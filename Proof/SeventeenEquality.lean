module

public import Proof.SeventeenPrices
public import Proof.SeventeenAllowance
public import Proof.SeventeenCover
public import Proof.FamilyBridge

@[expose] public section

noncomputable section
namespace Zolotarev.Seventeen

open MeasureTheory Set Real BerryEsseen Match Bridge Phase Seven.Direct
open Grid (model17)

lemma charged : Family.Allowance model17 14 lowConstant := by
  intro μ _ hm hp
  have hh : quadratic model17 (p μ) = penalty (p μ) := by
    norm_num [quadratic,model17,Grid.output,penalty]
    ring
  rw [hh]
  simpa only [show model17.n = 17 from rfl,Nat.cast_ofNat] using allowance_net hm hp

theorem seventeen : BerryEsseen.optimalConstant 17 = Zolotarev.Bridge.CQ 17 := by
  refine Family.finish (m := model17) (d := 14) (k := 4124) rfl (by decide)
    ?_ (by norm_num [lowConstant]) lower17 large_excluded prices charged Grid.cover17
  exact sqrt_le_iff.mpr ⟨by norm_num,by norm_num [model17]⟩

end Zolotarev.Seventeen
