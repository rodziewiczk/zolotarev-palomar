module

public import Proof.FamilyRows
public import Proof.FamilyBounds

@[expose] public section

noncomputable section
namespace Zolotarev.Family
open MeasureTheory Set Real Cut LocalRow LocalRow.AtFamily

variable {μ ν : Measure ℝ} {s w H : ℝ}

def budget (flag : Bool) (s : ℝ) :=
  if flag then min 0.1294 (2.8*(s-0.378)) else min 0.028 (2.65*(s-0.378))

def Available (flag : Bool) (s : ℝ) :=
  ∃ d : LocalRow, d.Scaled 8 m 0.30 1.16 ∧ d.plus = flag ∧
    s ∈ Icc d.s.l d.u ∧ budget flag s ≤ d.τ

lemma upper (hp : s ∈ Icc (0.378:ℝ) 0.475) : Available true s := by
  rcases le_total s 0.411 with hu0|hl0
  · refine ⟨row0,checked0,rfl,⟨hp.1,hu0⟩,?_⟩
    change min 0.1294 (2.8*(s-0.378)) ≤ 0.0924
    exact (min_le_right _ _).trans (by linarith only [hu0])
  rcases le_total s 0.424 with hu1|hl1
  · refine ⟨row1,checked1,rfl,⟨hl0,hu1⟩,?_⟩
    change min 0.1294 (2.8*(s-0.378)) ≤ 0.1288
    exact (min_le_right _ _).trans (by linarith only [hu1])
  rcases le_total s 0.436 with hu2|hl2
  · refine ⟨row2,checked2,rfl,⟨hl1,hu2⟩,?_⟩
    exact min_le_left _ _
  rcases le_total s 0.447 with hu3|hl3
  · refine ⟨row3,checked3,rfl,⟨hl2,hu3⟩,?_⟩
    exact min_le_left _ _
  rcases le_total s 0.457 with hu4|hl4
  · refine ⟨row4,checked4,rfl,⟨hl3,hu4⟩,?_⟩
    exact min_le_left _ _
  rcases le_total s 0.465 with hu5|hl5
  · refine ⟨row5,checked5,rfl,⟨hl4,hu5⟩,?_⟩
    exact min_le_left _ _
  rcases le_total s 0.471 with hu6|hl6
  · refine ⟨row6,checked6,rfl,⟨hl5,hu6⟩,?_⟩
    exact min_le_left _ _
  refine ⟨row7,checked7,rfl,⟨hl6,hp.2⟩,?_⟩
  exact min_le_left _ _

lemma lower (hp : s ∈ Icc (0.378:ℝ) 0.475) : Available false s := by
  rcases le_total s 0.384 with hu8|hl8
  · refine ⟨row8,checked8,rfl,⟨hp.1,hu8⟩,?_⟩
    change min 0.028 (2.65*(s-0.378)) ≤ 0.0159
    exact (min_le_right _ _).trans (by linarith only [hu8])
  rcases le_total s 0.406 with hu9|hl9
  · refine ⟨row9,checked9,rfl,⟨hl8,hu9⟩,?_⟩
    exact min_le_left _ _
  refine ⟨row10,checked10,rfl,⟨hl9,hp.2⟩,?_⟩
  exact min_le_left _ _

theorem select (h : Control μ ν s w)
    (hw : w = s*(1-s)+variance μ ν s) (hv : 0 < variance μ ν s)
    (hh : H ≤ 0) (hh' : H^2 ≤ 1.16) :
    ∃ d : LocalRow, d.Safe 8 m ∧ d.Fits 8 μ ν s (√w*0.30) (H*√w) := by
  have hw' : 0 ≤ w := by nlinarith [h.range.1,h.range.2]
  have he : ∃ f : Bool, Available f s ∧ ordered f (second μ) (second ν) ∧
      need f μ ν s ≤ budget f s*w := by
    rcases le_total (second μ) (second ν) with h₀|h₀
    · refine ⟨true,upper h.range,h₀,?_⟩
      simp only [need,budget,ite_true,min_mul_of_nonneg _ _ hw']
      exact le_min h.total h.tilted
    · refine ⟨false,lower h.range,h₀,?_⟩
      simp only [need,budget,Bool.false_eq_true,ite_false,min_mul_of_nonneg _ _ hw']
      exact le_min h.lower h.sloped
  obtain ⟨f,⟨d,hd,rfl,hp,ht⟩,ho,hf⟩ := he
  exact ⟨d,hd.toSafe,hd.fit hp hw hv hh hh' ho (hf.trans (mul_le_mul_of_nonneg_right ht hw'))⟩

end Zolotarev.Family
