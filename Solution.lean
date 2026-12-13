module

public import Proof.SharpZolotarev

public section
open MeasureTheory ProbabilityTheory Filter BerryEsseen
open scoped Topology

/-- Sharp i.i.d. inequality, two-point optimality, strictness and sharpness in the limit. -/
theorem SharpIID.zolotarev :
    (∀ n : ℕ, 1 ≤ n → ∀ P : ProbabilityMeasure ℝ, StandardizedLaw P →
      kolmogorovDistance P n < esseenConstant * thirdAbsoluteMoment P / Real.sqrt (n : ℝ)) ∧
    (∀ n : ℕ, 1 ≤ n → optimalConstant n = Zolotarev.Bridge.CQ n ∧ optimalConstant n < esseenConstant) ∧
    IsLUB {c : ℝ | ∃ n : ℕ, 0 < n ∧ c = optimalConstant n} esseenConstant ∧
    Tendsto optimalConstant atTop (𝓝 esseenConstant) := by
  exact ⟨fun _ hn _ hP => Zolotarev.berry_esseen_strict hn hP,
    fun _ hn => ⟨Zolotarev.two_point_optimal hn, Zolotarev.optimalConstant_strict hn⟩,
    Zolotarev.optimality, Zolotarev.limit_optimal⟩
