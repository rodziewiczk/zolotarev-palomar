module

public import Proof.ElevenPrices
public import Proof.ElevenAllowance
public import Proof.ElevenCover
public import Proof.FamilyBridge

@[expose] public section

noncomputable section
namespace Zolotarev.Eleven

open MeasureTheory Set Real BerryEsseen Match Bridge Phase Seven.Direct
open Grid (model11)

lemma charged : Family.Allowance model11 8 lowConstant := by
  intro μ _ hm hp
  have hh : quadratic model11 (p μ) = penalty (p μ) := by
    norm_num [quadratic,model11,Grid.output,penalty]
    ring
  rw [hh]
  simpa only [show model11.n = 11 from rfl,Nat.cast_ofNat] using allowance_net hm hp

theorem eleven : BerryEsseen.optimalConstant 11 = Zolotarev.Bridge.CQ 11 := by
  refine Family.finish (m := model11) (d := 8) (k := 3317) rfl (by decide)
    ?_ (by norm_num [lowConstant]) lower11 large_excluded prices charged Grid.cover11
  exact sqrt_le_iff.mpr ⟨by norm_num,by norm_num [model11]⟩

end Zolotarev.Eleven
