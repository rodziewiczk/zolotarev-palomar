module

public import Proof.SmallLower

@[expose] public section

/-! Direct rational tests at individual binomial jumps. -/
noncomputable section
namespace Zolotarev.Uniform
open Real Set Bridge BerryEsseen Seven.Direct
set_option maxHeartbeats 3200000

theorem direct39 : 0.409733 - (0.0423:ℝ)/39 < CQ 39 := by
  apply jump_lower 39 16 (24375/58231) (179400/58231) (42015522/1000000000)
  all_goals norm_num [mem_Ioo,cdfPartial,cdfTerm,Finset.sum_range_succ,
    Nat.factorial,bernoulliSumMass,Nat.choose]

theorem direct40 : 0.409733 - (0.0423:ℝ)/40 < CQ 40 := by
  apply jump_lower 40 16 (21160/51785) (161000/51785) (44115452/1000000000)
  all_goals norm_num [mem_Ioo,cdfPartial,cdfTerm,Finset.sum_range_succ,
    Nat.factorial,bernoulliSumMass,Nat.choose]

theorem direct41 : 0.409733 - (0.0423:ℝ)/41 < CQ 41 := by
  apply jump_lower 41 17 (44649/105658) (334191/105658) (41020062/1000000000)
  all_goals norm_num [mem_Ioo,cdfPartial,cdfTerm,Finset.sum_range_succ,
    Nat.factorial,bernoulliSumMass,Nat.choose]

theorem direct42 : 0.409733 - (0.0423:ℝ)/42 < CQ 42 := by
  apply jump_lower 42 17 (28392/68793) (219492/68793) (41696994/1000000000)
  all_goals norm_num [mem_Ioo,cdfPartial,cdfTerm,Finset.sum_range_succ,
    Nat.factorial,bernoulliSumMass,Nat.choose]

end Zolotarev.Uniform
