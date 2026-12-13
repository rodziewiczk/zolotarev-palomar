module

public import Proof.SmallLower

@[expose] public section

/-! Direct rational tests at individual binomial jumps. -/
noncomputable section
namespace Zolotarev.Uniform
open Real Set Bridge BerryEsseen Seven.Direct
set_option maxHeartbeats 3200000

theorem direct27 : 0.409733 - (0.0423:ℝ)/27 < CQ 27 := by
  apply jump_lower 27 11 (18252/43533) (111618/43533) (49698293/1000000000)
  all_goals norm_num [mem_Ioo,cdfPartial,cdfTerm,Finset.sum_range_succ,
    Nat.factorial,bernoulliSumMass,Nat.choose]

theorem direct28 : 0.409733 - (0.0423:ℝ)/28 < CQ 28 := by
  apply jump_lower 28 11 (13552/33433) (86856/33433) (53545826/1000000000)
  all_goals norm_num [mem_Ioo,cdfPartial,cdfTerm,Finset.sum_range_succ,
    Nat.factorial,bernoulliSumMass,Nat.choose]

theorem direct29 : 0.409733 - (0.0423:ℝ)/29 < CQ 29 := by
  apply jump_lower 29 12 (39701/93525) (248936/93525) (46416323/1000000000)
  all_goals norm_num [mem_Ioo,cdfPartial,cdfTerm,Finset.sum_range_succ,
    Nat.factorial,bernoulliSumMass,Nat.choose]

theorem direct30 : 0.409733 - (0.0423:ℝ)/30 < CQ 30 := by
  apply jump_lower 30 12 (43320/105321) (283860/105321) (50108403/1000000000)
  all_goals norm_num [mem_Ioo,cdfPartial,cdfTerm,Finset.sum_range_succ,
    Nat.factorial,bernoulliSumMass,Nat.choose]

end Zolotarev.Uniform
