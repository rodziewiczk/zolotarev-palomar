module

public import Proof.SmallLower

@[expose] public section

/-! Direct rational tests at individual binomial jumps. -/
noncomputable section
namespace Zolotarev.Uniform
open Real Set Bridge BerryEsseen Seven.Direct
set_option maxHeartbeats 3200000

theorem direct21 : 0.409733 - (0.0423:ℝ)/21 < CQ 21 := by
  apply jump_lower 21 8 (18900/47461) (106470/47461) (64213374/1000000000)
  all_goals norm_num [mem_Ioo,cdfPartial,cdfTerm,Finset.sum_range_succ,
    Nat.factorial,bernoulliSumMass,Nat.choose]

theorem direct47 : 0.409733 - (0.0423:ℝ)/47 < CQ 47 := by
  apply jump_lower 47 19 (1175/2856) (9635/2856) (39724811/1000000000)
  all_goals norm_num [mem_Ioo,cdfPartial,cdfTerm,Finset.sum_range_succ,
    Nat.factorial,bernoulliSumMass,Nat.choose]

end Zolotarev.Uniform
