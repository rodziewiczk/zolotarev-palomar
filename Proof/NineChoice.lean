module

public import Proof.NineRows
public import Proof.NineBounds

@[expose] public section

noncomputable section
namespace Zolotarev.Nine
open MeasureTheory Set Real Cut LocalRow LocalRow.AtNine

variable {μ ν : Measure ℝ} {s w H : ℝ}

def budget (flag : Bool) (s : ℝ) :=
  if flag then min 0.1243 (3.04*(s-0.367)) else min 0.0192 (2.65*(s-0.367))

def Available (flag : Bool) (s : ℝ) :=
  ∃ d : LocalRow, d.Scaled 9 m 0.32 1.19 ∧ d.plus = flag ∧
    s ∈ Icc d.s.l d.u ∧ budget flag s ≤ d.τ

lemma upper (hp : s ∈ Icc (0.367:ℝ) 0.453) : Available true s := by
  rcases le_total s 0.393 with hu0|hl0
  · refine ⟨row0,checked0,rfl,⟨hp.1,hu0⟩,?_⟩
    change min 0.1243 (3.04*(s-0.367)) ≤ 0.07904
    exact (min_le_right _ _).trans (by linarith only [hu0])
  rcases le_total s 0.402 with hu1|hl1
  · refine ⟨row1,checked1,rfl,⟨hl0,hu1⟩,?_⟩
    change min 0.1243 (3.04*(s-0.367)) ≤ 0.1064
    exact (min_le_right _ _).trans (by linarith only [hu1])
  rcases le_total s 0.406 with hu2|hl2
  · refine ⟨row2,checked2,rfl,⟨hl1,hu2⟩,?_⟩
    change min 0.1243 (3.04*(s-0.367)) ≤ 0.11856
    exact (min_le_right _ _).trans (by linarith only [hu2])
  rcases le_total s 0.407 with hu3|hl3
  · refine ⟨row3,checked3,rfl,⟨hl2,hu3⟩,?_⟩
    change min 0.1243 (3.04*(s-0.367)) ≤ 0.1216
    exact (min_le_right _ _).trans (by linarith only [hu3])
  rcases le_total s 0.408 with hu4|hl4
  · refine ⟨row4,checked4,rfl,⟨hl3,hu4⟩,?_⟩
    exact min_le_left _ _
  rcases le_total s 0.411 with hu5|hl5
  · refine ⟨row5,checked5,rfl,⟨hl4,hu5⟩,?_⟩
    exact min_le_left _ _
  rcases le_total s 0.419 with hu6|hl6
  · refine ⟨row6,checked6,rfl,⟨hl5,hu6⟩,?_⟩
    exact min_le_left _ _
  rcases le_total s 0.442 with hu7|hl7
  · refine ⟨row7,checked7,rfl,⟨hl6,hu7⟩,?_⟩
    exact min_le_left _ _
  refine ⟨row8,checked8,rfl,⟨hl7,hp.2⟩,?_⟩
  exact min_le_left _ _

lemma lower (hp : s ∈ Icc (0.367:ℝ) 0.453) : Available false s := by
  rcases le_total s 0.368 with hu9|hl9
  · refine ⟨row9,checked9,rfl,⟨hp.1,hu9⟩,?_⟩
    change min 0.0192 (2.65*(s-0.367)) ≤ 0.00265
    exact (min_le_right _ _).trans (by linarith only [hu9])
  rcases le_total s 0.369 with hu10|hl10
  · refine ⟨row10,checked10,rfl,⟨hl9,hu10⟩,?_⟩
    change min 0.0192 (2.65*(s-0.367)) ≤ 0.0053
    exact (min_le_right _ _).trans (by linarith only [hu10])
  rcases le_total s 0.37 with hu11|hl11
  · refine ⟨row11,checked11,rfl,⟨hl10,hu11⟩,?_⟩
    change min 0.0192 (2.65*(s-0.367)) ≤ 0.00795
    exact (min_le_right _ _).trans (by linarith only [hu11])
  rcases le_total s 0.372 with hu12|hl12
  · refine ⟨row12,checked12,rfl,⟨hl11,hu12⟩,?_⟩
    change min 0.0192 (2.65*(s-0.367)) ≤ 0.01325
    exact (min_le_right _ _).trans (by linarith only [hu12])
  rcases le_total s 0.374 with hu13|hl13
  · refine ⟨row13,checked13,rfl,⟨hl12,hu13⟩,?_⟩
    change min 0.0192 (2.65*(s-0.367)) ≤ 0.01855
    exact (min_le_right _ _).trans (by linarith only [hu13])
  rcases le_total s 0.406 with hu14|hl14
  · refine ⟨row14,checked14,rfl,⟨hl13,hu14⟩,?_⟩
    exact min_le_left _ _
  refine ⟨row15,checked15,rfl,⟨hl14,hp.2⟩,?_⟩
  exact min_le_left _ _

theorem select (h : Control μ ν s w)
    (hw : w = s*(1-s)+variance μ ν s) (hv : 0 < variance μ ν s)
    (hh : H ≤ 0) (hh' : H^2 ≤ 1.19) :
    ∃ d : LocalRow, d.Safe 9 m ∧ d.Fits 9 μ ν s (√w*0.32) (H*√w) := by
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

end Zolotarev.Nine
