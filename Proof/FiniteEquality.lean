module

public import Proof.FiveEquality
public import Proof.SixEquality
public import Proof.SevenEquality
public import Proof.EightEquality
public import Proof.NineEquality
public import Proof.TenEquality
public import Proof.ElevenEquality
public import Proof.TwelveEquality
public import Proof.ThirteenEquality
public import Proof.FourteenEquality
public import Proof.FifteenEquality
public import Proof.SixteenEquality
public import Proof.SeventeenEquality
public import Proof.EighteenEquality

@[expose] public section

/-! Equality on the full integer interval, with the original constants. -/

namespace Zolotarev

theorem five_through_eighteen {n : ℕ} (h : 5 ≤ n) (h' : n ≤ 18) :
    BerryEsseen.optimalConstant n = Bridge.CQ n := by
  interval_cases n
  · exact Five.five
  · exact Six.six
  · exact Seven.seven
  · exact Eight.eight
  · exact Nine.nine
  · exact Ten.ten
  · exact Eleven.eleven
  · exact Twelve.twelve
  · exact Thirteen.thirteen
  · exact Fourteen.fourteen
  · exact Fifteen.fifteen
  · exact Sixteen.sixteen
  · exact Seventeen.seventeen
  · exact Eighteen.eighteen

end Zolotarev
