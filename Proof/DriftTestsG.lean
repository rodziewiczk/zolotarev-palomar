module

public import Proof.SmallLower

@[expose] public section

/-! Direct rational tests at individual binomial jumps. -/
noncomputable section
namespace Zolotarev.Uniform
open Real Set Bridge BerryEsseen Seven.Direct
set_option maxHeartbeats 3200000

theorem direct43 : 0.409733 - (0.0423:ℝ)/43 < CQ 43 := by
  apply jump_lower 43 18 (7267/17068) (55341/17068) (37839725/1000000000)
  all_goals norm_num [mem_Ioo,cdfPartial,cdfTerm,Finset.sum_range_succ,
    Nat.factorial,bernoulliSumMass,Nat.choose]

theorem direct44 : 0.409733 - (0.0423:ℝ)/44 < CQ 44 := by
  apply jump_lower 44 18 (32076/77020) (251856/77020) (39510053/1000000000)
  all_goals norm_num [mem_Ioo,cdfPartial,cdfTerm,Finset.sum_range_succ,
    Nat.factorial,bernoulliSumMass,Nat.choose]

theorem direct45 : 0.409733 - (0.0423:ℝ)/45 < CQ 45 := by
  apply jump_lower 45 19 (32805/76486) (253935/76486) (36070490/1000000000)
  all_goals norm_num [mem_Ioo,cdfPartial,cdfTerm,Finset.sum_range_succ,
    Nat.factorial,bernoulliSumMass,Nat.choose]

theorem direct46 : 0.409733 - (0.0423:ℝ)/46 < CQ 46 := by
  apply jump_lower 46 19 (44206/105215) (352222/105215) (38890942/1000000000)
  all_goals norm_num [mem_Ioo,cdfPartial,cdfTerm,Finset.sum_range_succ,
    Nat.factorial,bernoulliSumMass,Nat.choose]

end Zolotarev.Uniform
