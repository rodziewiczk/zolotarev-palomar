module

public import Proof.SmallLower

@[expose] public section

/-! Direct rational tests at individual binomial jumps. -/
noncomputable section
namespace Zolotarev.Uniform
open Real Set Bridge BerryEsseen Seven.Direct
set_option maxHeartbeats 3200000

theorem direct35 : 0.409733 - (0.0423:ℝ)/35 < CQ 35 := by
  apply jump_lower 35 14 (3500/8541) (24850/8541) (46865698/1000000000)
  all_goals norm_num [mem_Ioo,cdfPartial,cdfTerm,Finset.sum_range_succ,
    Nat.factorial,bernoulliSumMass,Nat.choose]

theorem direct36 : 0.409733 - (0.0423:ℝ)/36 < CQ 36 := by
  apply jump_lower 36 15 (44100/103636) (307440/103636) (42816967/1000000000)
  all_goals norm_num [mem_Ioo,cdfPartial,cdfTerm,Finset.sum_range_succ,
    Nat.factorial,bernoulliSumMass,Nat.choose]

theorem direct37 : 0.409733 - (0.0423:ℝ)/37 < CQ 37 := by
  apply jump_lower 37 15 (6253/15089) (45214/15089) (44255337/1000000000)
  all_goals norm_num [mem_Ioo,cdfPartial,cdfTerm,Finset.sum_range_succ,
    Nat.factorial,bernoulliSumMass,Nat.choose]

theorem direct38 : 0.409733 - (0.0423:ℝ)/38 < CQ 38 := by
  apply jump_lower 38 16 (3078/7174) (21888/7174) (39668213/1000000000)
  all_goals norm_num [mem_Ioo,cdfPartial,cdfTerm,Finset.sum_range_succ,
    Nat.factorial,bernoulliSumMass,Nat.choose]

end Zolotarev.Uniform
