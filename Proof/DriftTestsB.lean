module

public import Proof.SmallLower

@[expose] public section

/-! Direct rational tests at individual binomial jumps. -/
noncomputable section
namespace Zolotarev.Uniform
open Real Set Bridge BerryEsseen Seven.Direct
set_option maxHeartbeats 3200000

theorem direct23 : 0.409733 - (0.0423:ℝ)/23 < CQ 23 := by
  apply jump_lower 23 9 (34983/86059) (202722/86059) (58974838/1000000000)
  all_goals norm_num [mem_Ioo,cdfPartial,cdfTerm,Finset.sum_range_succ,
    Nat.factorial,bernoulliSumMass,Nat.choose]

theorem direct24 : 0.409733 - (0.0423:ℝ)/24 < CQ 24 := by
  apply jump_lower 24 10 (9600/22369) (54240/22369) (49227297/1000000000)
  all_goals norm_num [mem_Ioo,cdfPartial,cdfTerm,Finset.sum_range_succ,
    Nat.factorial,bernoulliSumMass,Nat.choose]

theorem direct25 : 0.409733 - (0.0423:ℝ)/25 < CQ 25 := by
  apply jump_lower 25 10 (13225/31994) (78775/31994) (53946816/1000000000)
  all_goals norm_num [mem_Ioo,cdfPartial,cdfTerm,Finset.sum_range_succ,
    Nat.factorial,bernoulliSumMass,Nat.choose]

theorem direct26 : 0.409733 - (0.0423:ℝ)/26 < CQ 26 := by
  apply jump_lower 26 11 (39546/91075) (230178/91075) (45606139/1000000000)
  all_goals norm_num [mem_Ioo,cdfPartial,cdfTerm,Finset.sum_range_succ,
    Nat.factorial,bernoulliSumMass,Nat.choose]

end Zolotarev.Uniform
