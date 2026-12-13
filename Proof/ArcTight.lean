module

public import Proof.ArcFinePrice
public import Proof.ArcSupplements
public import Proof.ArcThree
public import Proof.ArcFour

@[expose] public section

/-! Final windows for fixed cuts in the two short samples. -/

noncomputable section
namespace Zolotarev
open MeasureTheory Match Bridge Phase Set Real BerryEsseen Seven.Comparison Seven.Direct

namespace Three

def Tight (μ : Measure ℝ) (H : ℝ) :=
  p μ ∈ Icc (0.414:ℝ) 0.444 ∧ H*r μ ∈ Icc (-0.375:ℝ) 0 ∧ excess μ ≤ 0.008 ∧
  (0.437 < p μ → excess μ ≤ 0.0058)

theorem tight (P : ProbabilityMeasure ℝ) (hP : StandardizedLaw P) (x : ℝ)
    (hb : Beats P 3 x) : Tight P (x*√3) := by
  have hm := standard_iff.mp hP
  have ha : Above P (x*√3) := by
    simpa only [Above,Small.Above,lowConstant,show sampleSize 0 = 3 from rfl,Nat.cast_ofNat] using
      Small.above_raw (d := 0) hP lower3.le hb
  have hw := first_window P hP x hb
  obtain ⟨hp,hr,_⟩ := window P hP x hb
  have hh := (Short.three_cost hm hw ha).trans (Arc.budget3 hm _ hw)
  have hz := nonneg_of_mul_nonneg_right
    ((mul_nonneg (by norm_num) hm.excess_nonneg).trans hh) (by positivity)
  have hu : position Arc.three P (x*√3) = 3*p P+x*√3*r P := by
    rw [position,show Arc.three.n = 3 from rfl,Nat.cast_ofNat]
  have hw' := Arc.supplement3 hp (t := position Arc.three P (x*√3))
    ⟨by linarith [hp.1,hr.1],by linarith [hp.2,hr.2]⟩ hz
  have hs : √3 ≤ (1.732051:ℝ) := sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  refine ⟨hw'.1,⟨by linarith [hw'.2.1],hr.2⟩,?_,?_⟩
  · linarith only [hh,mul_le_mul hs hw'.2.2.1.le hz (by norm_num)]
  · intro h
    linarith only [hh,mul_le_mul hs (hw'.2.2.2 h).le hz (by norm_num)]

end Three

namespace Four

def Tight (μ : Measure ℝ) (H : ℝ) :=
  p μ ∈ Icc (0.3565:ℝ) 0.362 ∧ H*r μ ∈ Icc (-0.443:ℝ) 0 ∧ excess μ ≤ 0.0013

theorem tight (P : ProbabilityMeasure ℝ) (hP : StandardizedLaw P) (x : ℝ)
    (hb : Beats P 4 x) : Tight P (x*√4) := by
  have hm := standard_iff.mp hP
  have ha : Above P (x*√4) := by
    simpa only [Above,Small.Above,lowConstant,show sampleSize 1 = 4 from rfl,Nat.cast_ofNat] using
      Small.above_raw (d := 1) hP lower4.le hb
  have hw := first_window P hP x hb
  obtain ⟨hp,hr,hd⟩ := window P hP x hb
  obtain ⟨hl,hu⟩ := Short.Grid.price_fine hm (x*√4) hp
  have hz : Short.Bound 0.143 0.97 P (x*√4) :=
    Short.retained_four hm hw ha hd hl (by norm_num) hu
  have he : position Grid.model4 P (x*√4) = 4*p P+x*√4*r P := by
    rw [position,show Grid.model4.n = 4 from rfl,Nat.cast_ofNat]
  have hh := Arc.supplement4 hp (t := position Grid.model4 P (x*√4))
    ⟨by linarith [hp.1,hr.1],by linarith [hp.2,hr.2]⟩
  rcases hh with ho|⟨hp',ht,ho⟩
  · have hh := hz.test (t := 1) (x := 0)
      (by norm_num) (by norm_num) (by constructor <;> norm_num)
      (by linarith [hm.excess_nonneg]) le_rfl
    apply False.elim
    apply not_le.mpr (Arc.excludes hm hw ho)
    convert hh using 2 <;> norm_num [Arc.Test.low,Arc.Test.tau,Arc.fine,Arc.rule,Joint.floor,Joint.threshold]
  refine ⟨hp',⟨by linarith,hr.2⟩,?_⟩
  by_contra! h
  have hh := hz.test (t := 0.83) (x := 0.0052)
    (by norm_num) (by norm_num) (by constructor <;> norm_num)
    (by linarith) (by norm_num)
  apply not_le.mpr (Arc.excludes hm hw ho)
  convert hh using 2 <;> norm_num [Arc.Test.low,Arc.Test.tau,Arc.finer,Joint.floor,Joint.threshold]

end Four
end Zolotarev
