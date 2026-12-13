module

public import Proof.PolarTaylor

@[expose] public section

/-! Remainder coefficients for arbitrary signed phase, including zero. -/
noncomputable section
namespace Zolotarev.Projection
open Real Set
variable {v y p z : ℝ}

structure Trig (t j l : ℝ) : Prop where
  cj : j ∈ Icc (0:ℝ) (1/2)
  sl : l ∈ Icc (0:ℝ) (1/6)
  clo : 1/2-t/24 ≤ j
  chi : j ≤ 1/2-t/24+t^2/720
  slo : 1/6-t/120 ≤ l
  shi : l ≤ 1/6-t/120+t^2/5040
  cosine : |1-t*j| ≤ 1
  sine : |1-t*l| ≤ 1

lemma trig_nn {x : ℝ} (hx : 0 ≤ x) :
    ∃ j l, Trig (x^2) j l ∧ cos x = 1-x^2*j ∧ sin x = x*(1-x^2*l) := by
  rcases hx.eq_or_lt with h|h
  · subst x
    exact ⟨1/2,1/6,by constructor <;> norm_num [mem_Icc],by simp,by simp⟩
  let j := (1-cos x)/x^2
  let l := (x-sin x)/x^3
  have hc : cos x = 1-x^2*j := by unfold j;field_simp;ring
  have hs : sin x = x*(1-x^2*l) := by unfold l;field_simp;ring
  refine ⟨j,l,?_,hc,hs⟩
  have hh : |1-x^2*l| ≤ 1 := by
    have hu := abs_sin_le_abs (x := x)
    rw [hs,abs_mul,abs_of_pos h] at hu
    exact le_of_mul_le_mul_left (by simpa only [mul_one] using hu) h
  constructor
  · unfold j
    rw [mem_Icc,le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]
    constructor <;> linarith only [cos_le_one x,Frequency.cos_lower x]
  · unfold l
    rw [mem_Icc,le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]
    constructor <;> linarith only [sin_le hx,Frequency.sin_lower x hx]
  · unfold j
    rw [le_div_iff₀ (by positivity)]
    linarith only [Phase.cos_fourth hx]
  · unfold j
    rw [div_le_iff₀ (by positivity)]
    linarith only [Phase.cos_sixth hx]
  · unfold l
    rw [le_div_iff₀ (by positivity)]
    linarith only [Phase.sin_fifth hx]
  · unfold l
    rw [div_le_iff₀ (by positivity)]
    have he := Phase.sin_seventh hx
    unfold Phase.sin7 at he
    linarith only [he]
  · rw [← hc]
    exact abs_cos_le_one x
  · exact hh

lemma trig (x : ℝ) :
    ∃ j l, Trig (x^2) j l ∧ cos x = 1-x^2*j ∧ sin x = x*(1-x^2*l) := by
  rcases le_total 0 x with hx|hx
  · exact trig_nn hx
  obtain ⟨j,l,ht,hc,hs⟩ := trig_nn (neg_nonneg.mpr hx)
  rw [cos_neg,neg_sq] at hc
  rw [sin_neg,neg_sq,neg_mul] at hs
  rw [neg_sq] at ht
  exact ⟨j,l,ht,hc,neg_injective hs⟩

end Zolotarev.Projection
