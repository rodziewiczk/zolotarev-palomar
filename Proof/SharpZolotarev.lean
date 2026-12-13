module

public import Proof.AllEquality
public import Proof.SchulzStrict
public import BerryEsseen.Targets

@[expose] public section

/-! Strict Berry–Esseen and the exact optimal constant. -/
noncomputable section
namespace Zolotarev
open MeasureTheory ProbabilityTheory Filter Set Real BerryEsseen Bridge
open scoped Topology
variable {n : ℕ} {P : ProbabilityMeasure ℝ}

theorem optimalConstant_strict (hn : 1 ≤ n) : optimalConstant n < esseenConstant :=
  (two_point_optimal hn).trans_lt (schulz hn)

theorem score_strict (hn : 1 ≤ n) (hP : StandardizedLaw P) :
    normalizedScore P n < esseenConstant :=
  (normalizedScore_le_optimalConstant hP n).trans_lt (optimalConstant_strict hn)

theorem berry_esseen_strict (hn : 1 ≤ n) (hP : StandardizedLaw P) :
    kolmogorovDistance P n < esseenConstant * thirdAbsoluteMoment P / √n := by
  have he := score_strict hn hP
  rw [normalizedScore,div_lt_iff₀ hP.thirdAbsoluteMoment_pos,mul_comm] at he
  exact (lt_div_iff₀ (sqrt_pos.mpr (Nat.cast_pos.mpr hn))).mpr he

theorem cdf_strict (hn : 1 ≤ n) (hP : StandardizedLaw P) (x : ℝ) :
    cdfError P n x < esseenConstant * thirdAbsoluteMoment P / √n :=
  (cdfError_le_kolmogorovDistance _ _ _).trans_lt (berry_esseen_strict hn hP)

theorem sharp_upper : SharpUpperBound :=
  fun _ hn _ hP x => (cdf_strict hn hP x).le

theorem finite_gap (hn : 19 ≤ n) :
    0 < esseenConstant - optimalConstant n ∧
    esseenConstant - optimalConstant n ≤ 0.0423/n := by
  have hh : 1 ≤ n := by omega
  refine ⟨sub_pos.mpr (optimalConstant_strict hh),?_⟩
  rw [two_point_optimal hh]
  have he := Uniform.target_le hn
  unfold Uniform.target at he
  linarith only [he]

theorem limit_optimal : Tendsto optimalConstant atTop (𝓝 esseenConstant) := by
  have hl : Tendsto Uniform.target atTop (𝓝 esseenConstant) := by
    have he := tendsto_const_nhds (x := esseenConstant) (f := (atTop : Filter ℕ))
    unfold Uniform.target
    simpa only [sub_zero] using he.sub
      ((tendsto_const_nhds (x := (0.0423:ℝ))).div_atTop tendsto_natCast_atTop_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop (19:ℕ)] with n hn
    exact (Uniform.target_le hn).trans (CQ_le _)
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  exact (optimalConstant_strict hn).le

theorem limit_CQ : Tendsto Bridge.CQ atTop (𝓝 esseenConstant) := by
  apply limit_optimal.congr'
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  exact two_point_optimal hn

theorem optimality : ConstantOptimality := by
  constructor
  · rintro a ⟨n,hn,rfl⟩
    exact (optimalConstant_strict hn).le
  intro u hu
  apply le_of_tendsto limit_optimal
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  exact hu ⟨n,hn,rfl⟩

theorem zolotarev : BerryEsseen.FullManuscriptStatement :=
  ⟨sharp_upper,optimality,limit_optimal⟩

end Zolotarev
