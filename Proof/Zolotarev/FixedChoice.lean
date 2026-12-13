module

public import Proof.Zolotarev.FixedRates

@[expose] public section

/-!
Select the rates without moving the cut. In the lower-variance case
the lower group's own prediction error bounds both groups.
-/

noncomputable section
namespace Zolotarev.Cut.LocalRow

open Set Real MeasureTheory

variable {μ ν : Measure ℝ} {p w H : ℝ}

lemma coordinates {n c τ R b S : ℝ} (hn : 0 ≤ n) (hp : p ∈ Icc (0.41:ℝ) 0.51)
    (hw : w = p*(1-p)+variance μ ν p) (hv : 0 < variance μ ν p)
    (hs : variance μ ν p ≤ τ*w) (ht : τ ∈ Ioo (0:ℝ) 1)
    (hh : H ≤ 0) (hh' : H^2 ≤ c)
    (hb : 0 < b) (hb' : 1/4/(1-τ) ≤ (4*b)^2)
    (hr : 0 < R) (hr' : c*(1/4/(1-τ)) ≤ R^2)
    (hc : n*τ*(1/4/(1-τ)) ≤ S) :
    √w/4 ∈ Icc a b ∧ H*√w ∈ Icc (-R) (max 0 (R-1)) ∧
    variance μ ν p ≤ p*(1-p)*(τ/(1-τ)) ∧ n*variance μ ν p ≤ S := by
  have ht' := sub_pos.mpr ht.2
  have hl : 0.2419 ≤ p*(1-p) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hp.1) (show 0 ≤ 0.59-p by linarith [hp.2])]
  have hwp : 0 ≤ w := by linarith
  have hu : w ≤ 1/4/(1-τ) := (le_div_iff₀ ht').mpr (by nlinarith [sq_nonneg (p-1/2)])
  have he := sq_sqrt hwp
  have hh₁ : H*√w ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hh (sqrt_nonneg _)
  have hh₂ : (H*√w)^2 ≤ R^2 := by
    rw [mul_pow,he]
    exact (mul_le_mul hh' hu hwp (by nlinarith [sq_nonneg H])).trans hr'
  refine ⟨⟨?_,?_⟩,⟨?_,hh₁.trans (le_max_left _ _)⟩,?_,?_⟩
  · unfold a
    nlinarith [sqrt_nonneg w]
  · linarith [sqrt_le_iff.mpr ⟨show 0 ≤ 4*b by positivity,hu.trans hb'⟩]
  · nlinarith
  · rw [← mul_div_assoc,le_div_iff₀ ht']
    linarith only [hs,congrArg (fun u => τ*u) hw]
  · exact (show n*variance μ ν p ≤ n*τ*(1/4/(1-τ)) by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hs.trans (mul_le_mul_of_nonneg_left hu ht.1.le)) hn).trans hc

namespace AtSeven

theorem select (hp : p ∈ Icc (0.41:ℝ) 0.51)
    (hw : w = p*(1-p)+variance μ ν p) (hv : 0 < variance μ ν p)
    (hs : variance μ ν p ≤ 0.095*w) (hl : second μ ≤ 0.040*w)
    (hh : H ≤ 0) (hh' : H^2 ≤ 1.243) :
    ∃ d : LocalRow, d.Safe 7 m ∧ d.Fits 7 μ ν p (√w/4) (H*√w) := by
  rcases le_total (second μ) (second ν) with h|h
  · obtain ⟨hy,hr,hv',hs'⟩ := coordinates (by norm_num : (0:ℝ) ≤ 7) hp hw hv hs (by constructor <;> norm_num) hh hh'
      (b := 0.1315) (by norm_num) (by norm_num) (R := 0.587) (by norm_num) (by norm_num)
      (S := 0.184) (by norm_num)
    have h₀ : 7*second μ ≤ 0.184 := by
      unfold variance at hs'
      nlinarith [mul_nonneg (show 0 ≤ p by linarith [hp.1]) (sub_nonneg.mpr h)]
    have h₁ : 7*second ν ≤ 0.450 := by
      have hμ : 0 ≤ second μ := integral_nonneg fun _ => sq_nonneg _
      have hν : 0 ≤ second ν := integral_nonneg fun _ => sq_nonneg _
      unfold variance at hs'
      linarith [mul_nonneg (show 0 ≤ 1-p by linarith [hp.2]) hμ,
        mul_le_mul_of_nonneg_right hp.1 hν]
    rcases le_total p 0.48 with hu|hu
    · exact ⟨upperA,upperA_safe,⟨hp.1,hu⟩,hy,hr,hv',hs',h₀,h₁,
        fun he => (he.not_ge h).elim,fun _ => rfl⟩
    · exact ⟨upperB,upperB_safe,⟨hu,hp.2⟩,hy,hr,hv',hs',h₀,h₁,
        fun he => (he.not_ge h).elim,fun _ => rfl⟩
  · have hs₀ : variance μ ν p ≤ 0.040*w := by
      unfold variance
      linarith [mul_le_mul_of_nonneg_left h (show 0 ≤ p by linarith [hp.1])]
    obtain ⟨hy,hr,hv',hs'⟩ := coordinates (by norm_num : (0:ℝ) ≤ 7) hp hw hv hs₀ (by constructor <;> norm_num) hh hh'
      (b := 0.1276) (by norm_num) (by norm_num) (R := 0.570) (by norm_num) (by norm_num)
      (S := 0.073) (by norm_num)
    have h₀ : 7*second μ ≤ 0.073 := by nlinarith [sq_nonneg (p-1/2)]
    have h₁ : 7*second ν ≤ 0.073 := by linarith
    rcases le_total p 0.425 with hu|hu
    · exact ⟨lowerA,lowerA_safe,⟨hp.1,hu⟩,hy,hr,hv',hs',h₀,h₁,
        fun _ => rfl,fun he => (he.not_ge h).elim⟩
    · exact ⟨lowerB,lowerB_safe,⟨hu,hp.2⟩,hy,hr,hv',hs',h₀,h₁,
        fun _ => rfl,fun he => (he.not_ge h).elim⟩

end AtSeven
end Zolotarev.Cut.LocalRow
