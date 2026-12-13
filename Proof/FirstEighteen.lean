module

public import Proof.OneEquality
public import Proof.TwoEquality
public import Proof.ThreeEquality
public import Proof.FourEquality
public import Proof.FiniteEquality

@[expose] public section

/-! Initial interval of sample sizes. No assumption on the asymptotic
constant or the Bernoulli problem is needed. -/

namespace Zolotarev

theorem one_through_eighteen {n : ℕ} (h : 1 ≤ n) (h' : n ≤ 18) :
    BerryEsseen.optimalConstant n = Bridge.CQ n := by
  by_cases hn : 5 ≤ n
  · exact five_through_eighteen hn h'
  have hu : n ≤ 4 := by omega
  interval_cases n
  · exact One.one
  · exact Two.two
  · exact Three.three
  · exact Four.four

end Zolotarev
