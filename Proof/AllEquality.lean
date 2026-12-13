module

public import Proof.FirstEighteen
public import Proof.TileAll

@[expose] public section

/-! Two-point optimality at every positive sample size. -/
namespace Zolotarev

theorem nineteen_and_above {n : ℕ} (hn : 19 ≤ n) :
    BerryEsseen.optimalConstant n = Bridge.CQ n :=
  Projection.equality hn (Projection.bound_all hn)

theorem two_point_optimal {n : ℕ} (hn : 1 ≤ n) :
    BerryEsseen.optimalConstant n = Bridge.CQ n := by
  rcases le_or_gt n 18 with h|h
  · exact one_through_eighteen hn h
  · exact nineteen_and_above h

end Zolotarev
