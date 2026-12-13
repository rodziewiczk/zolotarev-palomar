module

public import Proof.SchulzCut

@[expose] public section

/-! The strict two-point inequality for the original supremum. -/
noncomputable section
namespace Zolotarev.Schulz
open Real Set BerryEsseen Bridge
open Filter MeasureTheory ProbabilityTheory
open scoped Topology
variable {n k : ℕ} {p : ℝ}

lemma norm_factor (n : ℕ) (hp : p ∈ Ioo (0:ℝ) 1) :
    √n / thirdAbsoluteMoment (standardizedBernoulli p hp) = σ n p/b p := by
  rw [thirdAbsoluteMoment_standardizedBernoulli,rhoB,σ,sqrt_mul (show 0 ≤ (n:ℝ) by positivity),
    show 1-2*p*(1-p) = b p by unfold b;ring]
  rw [div_div_eq_mul_div]

lemma score_bound {c : ℝ} (hn : 0 < n) (hc : 0 ≤ c) (hb : Bounds n c)
    (hp : p ∈ Ioo (0:ℝ) 1) : normalizedScore (standardizedBernoulli p hp) n ≤ c := by
  have he := div_pos (σpos hn hp) (b_pos p)
  rw [normalizedScore,mul_comm,mul_div_assoc,norm_factor n hp,← le_div_iff₀ he,kolmogorovDistance]
  apply csSup_le (range_nonempty _)
  rintro _ ⟨x,rfl⟩
  rw [le_div_iff₀ he,mul_comm]
  exact pointwise hn hc hb hp x

end Zolotarev.Schulz

namespace Zolotarev
open BerryEsseen Bridge Schulz Set

theorem schulz {n : ℕ} (hn : 1 ≤ n) : Bridge.CQ n < esseenConstant := by
  obtain ⟨c,hc,hl,hb⟩ := uniform_jumps hn
  apply lt_of_le_of_lt _ hl
  have hp : (1/2:ℝ) ∈ Ioo (0:ℝ) 1 := by constructor <;> norm_num
  apply csSup_le (show (binaryScores n).Nonempty from ⟨_,_,hp,rfl⟩)
  rintro _ ⟨p,hp,rfl⟩
  exact score_bound hn hc hb hp

end Zolotarev
