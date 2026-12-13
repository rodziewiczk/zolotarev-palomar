module

public import Proof.FiveLower

@[expose] public section

/-! A common exact test at a displaced binomial jump. Choosing the odds as
n times a rational square keeps the standard deviation rational. -/
noncomputable section
namespace Zolotarev.Bridge
open Set Real BerryEsseen Seven.Direct

lemma jump_lower (n k : ℕ) (p d g c : ℝ) (hn : 0 < n) (hk : k ≤ n)
    (hp : p ∈ Ioo (0:ℝ) 1) (hd : 0 < d) (hs : (n:ℝ)*(p*(1-p)) = d^2)
    (hz : 0 ≤ ((n:ℝ)*p-k)/d)
    (hg : g*(250663/100000) ≤ cdfPartial 13 (((n:ℝ)*p-k)/d))
    (hc : c*(1-2*p*(1-p)) < d*((∑ j ∈ Finset.range (k+1), bernoulliSumMass p n j)-(1/2-g))) :
    c < CQ n := by
  have ht := binary_scaled hp n (bernoulliSumAtom p n k)
  rw [closedCDF_standardizedBernoulli_sum p hp n hn k hk,bernoulliSumAtom,hs,
    sqrt_sq hd.le,show ((k:ℝ)-n*p)/d = -(((n:ℝ)*p-k)/d) by ring] at ht
  have ha := mul_le_mul_of_nonneg_left (cdf_at_negative hz hg) hd.le
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ 1-2*p*(1-p) by nlinarith [sq_nonneg (p-1/2)])
  linarith only [hc,ht,ha]

set_option maxHeartbeats 2800000

theorem lower3 : (39815:ℝ)/100000 < CQ 3 := by
  apply jump_lower 3 1 (19200/44481) (38160/44481) (13449753/100000000)
  all_goals norm_num [mem_Ioo,cdfPartial,cdfTerm,Finset.sum_range_succ,
    Nat.factorial,bernoulliSumMass,Nat.choose]

theorem lower4 : (39508:ℝ)/100000 < CQ 4 := by
  apply jump_lower 4 1 (8464/23593) (22632/23593) (17489577/100000000)
  all_goals norm_num [mem_Ioo,cdfPartial,cdfTerm,Finset.sum_range_succ,
    Nat.factorial,bernoulliSumMass,Nat.choose]

theorem lower6 : (40374:ℝ)/100000 < CQ 6 := by
  apply jump_lower 6 2 (6144/15553) (18624/15553) (12140417/100000000)
  all_goals norm_num [mem_Ioo,cdfPartial,cdfTerm,Finset.sum_range_succ,
    Nat.factorial,bernoulliSumMass,Nat.choose]

theorem lower8 : (40601:ℝ)/100000 < CQ 8 := by
  apply jump_lower 8 3 (10952/26328) (36704/26328) (9296492/100000000)
  all_goals norm_num [mem_Ioo,cdfPartial,cdfTerm,Finset.sum_range_succ,
    Nat.factorial,bernoulliSumMass,Nat.choose]

theorem lower9 : (40367:ℝ)/100000 < CQ 9 := by
  apply jump_lower 9 3 (3600/9529) (13860/9529) (10838337/100000000)
  all_goals norm_num [mem_Ioo,cdfPartial,cdfTerm,Finset.sum_range_succ,
    Nat.factorial,bernoulliSumMass,Nat.choose]

theorem lower10 : (40650:ℝ)/100000 < CQ 10 := by
  apply jump_lower 10 4 (15210/35374) (55380/35374) (7592402/100000000)
  all_goals norm_num [mem_Ioo,cdfPartial,cdfTerm,Finset.sum_range_succ,
    Nat.factorial,bernoulliSumMass,Nat.choose]

theorem lower11 : (40633:ℝ)/100000 < CQ 11 := by
  apply jump_lower 11 4 (12716/32037) (51986/32037) (8924335/100000000)
  all_goals norm_num [mem_Ioo,cdfPartial,cdfTerm,Finset.sum_range_succ,
    Nat.factorial,bernoulliSumMass,Nat.choose]

theorem lower12 : (40640:ℝ)/100000 < CQ 12 := by
  apply jump_lower 12 5 (1452/3301) (5676/3301) (6431151/100000000)
  all_goals norm_num [mem_Ioo,cdfPartial,cdfTerm,Finset.sum_range_succ,
    Nat.factorial,bernoulliSumMass,Nat.choose]

theorem lower13 : (40742:ℝ)/100000 < CQ 13 := by
  apply jump_lower 13 5 (8125/19789) (35100/19789) (7546816/100000000)
  all_goals norm_num [mem_Ioo,cdfPartial,cdfTerm,Finset.sum_range_succ,
    Nat.factorial,bernoulliSumMass,Nat.choose]

theorem lower14 : (40609:ℝ)/100000 < CQ 14 := by
  apply jump_lower 14 6 (13454/30095) (55986/30095) (5530273/100000000)
  all_goals norm_num [mem_Ioo,cdfPartial,cdfTerm,Finset.sum_range_succ,
    Nat.factorial,bernoulliSumMass,Nat.choose]

theorem lower15 : (40780:ℝ)/100000 < CQ 15 := by
  apply jump_lower 15 6 (8640/20521) (39240/20521) (6552194/100000000)
  all_goals norm_num [mem_Ioo,cdfPartial,cdfTerm,Finset.sum_range_succ,
    Nat.factorial,bernoulliSumMass,Nat.choose]

theorem lower16 : (40725:ℝ)/100000 < CQ 16 := by
  apply jump_lower 16 6 (2704/6800) (13312/6800) (7342314/100000000)
  all_goals norm_num [mem_Ioo,cdfPartial,cdfTerm,Finset.sum_range_succ,
    Nat.factorial,bernoulliSumMass,Nat.choose]

theorem lower17 : (40781:ℝ)/100000 < CQ 17 := by
  apply jump_lower 17 7 (272/633) (1292/633) (5937338/100000000)
  all_goals norm_num [mem_Ioo,cdfPartial,cdfTerm,Finset.sum_range_succ,
    Nat.factorial,bernoulliSumMass,Nat.choose]

theorem lower18 : (40798:ℝ)/100000 < CQ 18 := by
  apply jump_lower 18 7 (1458/3574) (7452/3574) (6533889/100000000)
  all_goals norm_num [mem_Ioo,cdfPartial,cdfTerm,Finset.sum_range_succ,
    Nat.factorial,bernoulliSumMass,Nat.choose]

end Zolotarev.Bridge
