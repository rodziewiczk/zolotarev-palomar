module

public import Proof.SmallLower

@[expose] public section

/-! Direct rational tests at individual binomial jumps. -/
noncomputable section
namespace Zolotarev.Uniform
open Real Set Bridge BerryEsseen Seven.Direct
set_option maxHeartbeats 3200000

theorem direct31 : 0.409733 - (0.0423:ℝ)/31 < CQ 31 := by
  apply jump_lower 31 13 (20956/48845) (134602/48845) (43337977/1000000000)
  all_goals norm_num [mem_Ioo,cdfPartial,cdfTerm,Finset.sum_range_succ,
    Nat.factorial,bernoulliSumMass,Nat.choose]

theorem direct32 : 0.409733 - (0.0423:ℝ)/32 < CQ 32 := by
  apply jump_lower 32 13 (16928/40644) (113344/40644) (46789298/1000000000)
  all_goals norm_num [mem_Ioo,cdfPartial,cdfTerm,Finset.sum_range_succ,
    Nat.factorial,bernoulliSumMass,Nat.choose]

theorem direct33 : 0.409733 - (0.0423:ℝ)/33 < CQ 33 := by
  apply jump_lower 33 13 (35937/88837) (250470/88837) (49313435/1000000000)
  all_goals norm_num [mem_Ioo,cdfPartial,cdfTerm,Finset.sum_range_succ,
    Nat.factorial,bernoulliSumMass,Nat.choose]

theorem direct34 : 0.409733 - (0.0423:ℝ)/34 < CQ 34 := by
  apply jump_lower 34 14 (32674/77618) (223448/77618) (43235736/1000000000)
  all_goals norm_num [mem_Ioo,cdfPartial,cdfTerm,Finset.sum_range_succ,
    Nat.factorial,bernoulliSumMass,Nat.choose]

end Zolotarev.Uniform
