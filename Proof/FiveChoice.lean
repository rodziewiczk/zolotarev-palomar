module

public import Proof.FiveRows
public import Proof.Zolotarev.FixedChoice

@[expose] public section

/-! Five summands at a fixed cut. The smaller radius permits a shorter
Gaussian displacement bound even for a smaller sum. -/

noncomputable section
namespace Zolotarev.Cut.LocalRow

open Set Real MeasureTheory

variable {μ ν : Measure ℝ} {p w H : ℝ}

namespace AtFive

theorem select (hp : p ∈ Icc (0.417:ℝ) 0.50)
    (hw : w = p*(1-p)+variance μ ν p) (hv : 0 < variance μ ν p)
    (hs : variance μ ν p ≤ 0.095*w) (hl : second μ ≤ 0.040*w)
    (hh : H ≤ 0) (hh' : H^2 ≤ 0.56) :
    ∃ d : LocalRow, d.Safe 5 m ∧ d.Fits 5 μ ν p (√w/4) (H*√w) := by
  have hx : p ∈ Icc (0.41:ℝ) 0.51 := ⟨by linarith [hp.1],by linarith [hp.2]⟩
  rcases le_total (second μ) (second ν) with h|h
  · obtain ⟨hy,hr,hv',hs'⟩ := coordinates (by norm_num : (0:ℝ) ≤ 5) hx hw hv hs (by constructor <;> norm_num) hh hh'
      (b := 0.1315) (by norm_num) (by norm_num) (R := 0.4) (by norm_num) (by norm_num)
      (S := 0.132) (by norm_num)
    have h₀ : 5*second μ ≤ 0.132 := by
      unfold variance at hs'
      nlinarith [mul_nonneg (show 0 ≤ p by linarith [hp.1]) (sub_nonneg.mpr h)]
    have h₁ : 5*second ν ≤ 0.317 := by
      have hμ : 0 ≤ second μ := integral_nonneg fun _ => sq_nonneg _
      have hν : 0 ≤ second ν := integral_nonneg fun _ => sq_nonneg _
      unfold variance at hs'
      linarith [mul_nonneg (show 0 ≤ 1-p by linarith [hp.2]) hμ,
        mul_le_mul_of_nonneg_right hp.1 hν]
    rcases le_total p 0.467 with hu|hu
    · exact ⟨upperA,upperA_safe,⟨hp.1,hu⟩,hy,hr,hv',hs',h₀,h₁,
        fun he => (he.not_ge h).elim,fun _ => rfl⟩
    · rcases le_total p 0.49 with hu'|hu'
      · exact ⟨upperB,upperB_safe,⟨hu,hu'⟩,hy,hr,hv',hs',h₀,h₁,
          fun he => (he.not_ge h).elim,fun _ => rfl⟩
      · exact ⟨upperC,upperC_safe,⟨hu',hp.2⟩,hy,hr,hv',hs',h₀,h₁,
          fun he => (he.not_ge h).elim,fun _ => rfl⟩
  · have hs₀ : variance μ ν p ≤ 0.040*w := by
      unfold variance
      linarith [mul_le_mul_of_nonneg_left h (show 0 ≤ p by linarith [hp.1])]
    obtain ⟨hy,hr,hv',hs'⟩ := coordinates (by norm_num : (0:ℝ) ≤ 5) hx hw hv hs₀ (by constructor <;> norm_num) hh hh'
      (b := 0.1276) (by norm_num) (by norm_num) (R := 0.4) (by norm_num) (by norm_num)
      (S := 0.053) (by norm_num)
    have h₀ : 5*second μ ≤ 0.053 := by nlinarith [sq_nonneg (p-1/2)]
    have h₁ : 5*second ν ≤ 0.053 := by linarith
    rcases le_total p 0.46 with hu|hu
    · exact ⟨lowerA,lowerA_safe,⟨hp.1,hu⟩,hy,hr,hv',hs',h₀,h₁,
        fun _ => rfl,fun he => (he.not_ge h).elim⟩
    · exact ⟨lowerB,lowerB_safe,⟨hu,hp.2⟩,hy,hr,hv',hs',h₀,h₁,
        fun _ => rfl,fun he => (he.not_ge h).elim⟩

end AtFive
end Zolotarev.Cut.LocalRow
