module

public import Proof.SmallLower

@[expose] public section

/-! Direct rational tests at individual binomial jumps. -/
noncomputable section
namespace Zolotarev.Uniform
open Real Set Bridge BerryEsseen Seven.Direct
set_option maxHeartbeats 3200000

theorem direct19 : 0.409733 - (0.0423:ℝ)/19 < CQ 19 := by
  apply jump_lower 19 8 (41971/96260) (208069/96260) (52325137/1000000000)
  all_goals norm_num [mem_Ioo,cdfPartial,cdfTerm,Finset.sum_range_succ,
    Nat.factorial,bernoulliSumMass,Nat.choose]

theorem direct20 : 0.409733 - (0.0423:ℝ)/20 < CQ 20 := by
  apply jump_lower 20 8 (38720/93009) (205040/93009) (58794088/1000000000)
  all_goals norm_num [mem_Ioo,cdfPartial,cdfTerm,Finset.sum_range_succ,
    Nat.factorial,bernoulliSumMass,Nat.choose]

theorem direct22 : 0.409733 - (0.0423:ℝ)/22 < CQ 22 := by
  apply jump_lower 22 9 (35200/83161) (192720/83161) (53558227/1000000000)
  all_goals norm_num [mem_Ioo,cdfPartial,cdfTerm,Finset.sum_range_succ,
    Nat.factorial,bernoulliSumMass,Nat.choose]

end Zolotarev.Uniform
