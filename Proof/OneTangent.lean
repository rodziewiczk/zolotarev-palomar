module

public import Proof.OnePolynomial

@[expose] public section

/-!
For a threshold below −3/5 choose a and −1/a as the two
contact points of the absolute cubic. The difference of the
two contact values is the coefficient of the tail probability.
-/
noncomputable section
namespace Zolotarev.One
open MeasureTheory Set Real BerryEsseen Bridge Phase Match

def bend (a : ℝ) := 3*(1+a^4)/(2*a*(1+a^2))
def tilt (a : ℝ) := 2*bend a*a-3*a^2
def value (a y : ℝ) := |y|^3 - bend a*y^2 + tilt a*y
def rightValue (a : ℝ) := (bend a-2*a)*a^2
def leftValue (a : ℝ) := (bend a-2/a)*(1/a)^2
def fee (a : ℝ) := rightValue a - leftValue a

variable {a y : ℝ}

lemma right_gap (a : ℝ) (hy : 0 ≤ y) :
    value a y - rightValue a = (y-a)^2*(y+2*a-bend a) := by
  rw [value,abs_of_nonneg hy,rightValue,tilt]
  ring

lemma left_gap (ha : 0 < a) (hy : y ≤ 0) :
    value a y - leftValue a = (y+1/a)^2*(-y+2/a-bend a) := by
  rw [value,abs_of_nonpos hy,leftValue,tilt,bend]
  field_simp
  ring

lemma contacts (ha : 0 < a) :
    bend a + leftValue a + fee a * mass a = moment a := by
  unfold fee rightValue leftValue mass moment bend
  field_simp
  ring

lemma bend_right (ha : 2/3 ≤ a) : bend a ≤ 2*a+0.6 := by
  have hp : 0 < a := by linarith
  rw [bend,div_le_iff₀ (by positivity)]
  have he (k : ℕ) := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2/3) ha k
  linarith only [ha,he 2,he 3,he 4]

lemma bend_left (ha : 0 < a) (hu : a ≤ 1) : bend a ≤ 2/a ∧ 0 ≤ tilt a := by
  have he : a^2 ≤ 1 := by nlinarith
  constructor
  · rw [bend,div_le_div_iff₀ (by positivity) ha]
    have hf : a^4 ≤ a^2 := by nlinarith [sq_nonneg a]
    linarith only [mul_le_mul_of_nonneg_left hf ha.le,ha,pow_nonneg ha.le 3]
  · have hh : tilt a = 3*(1-a^2)/(1+a^2) := by
      unfold tilt bend
      field_simp
      ring
    rw [hh]
    exact div_nonneg (by linarith) (by positivity)

lemma left_minorant (ha : 0 < a) (hu : a ≤ 1) (y : ℝ) :
    leftValue a ≤ value a y := by
  obtain ⟨hl,ht⟩ := bend_left ha hu
  have hh (t : ℝ) (h : t ≤ 0) : leftValue a ≤ value a t := by
    rw [← sub_nonneg,left_gap ha h]
    exact mul_nonneg (sq_nonneg _) (by linarith)
  rcases le_total y 0 with hy|hy
  · exact hh y hy
  apply (hh (-y) (neg_nonpos.mpr hy)).trans
  simp only [value,abs_neg,neg_sq,mul_neg]
  linarith [mul_nonneg ht hy]

theorem tangent {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {x : ℝ} (hx : x ≤ -0.6) (ha : 2/3 ≤ a) (hu : a ≤ 1) :
    moment a + fee a * (closedCDF P x - mass a) ≤ ρ P := by
  have hp : 0 < a := by linarith
  have hh := integrate (x := x) (k := fee a) (c := 1) (d := -bend a)
    (e := tilt a) (f := -leftValue a) hP (by
      intro y
      unfold closed fee
      split
      next h =>
        have he : rightValue a ≤ value a y := by
          rw [← sub_nonneg,right_gap a (by linarith)]
          exact mul_nonneg (sq_nonneg _) (by linarith [bend_right ha])
        unfold value at he
        linarith only [he]
      next =>
        have he := left_minorant hp hu y
        unfold value at he
        linarith only [he])
  linarith only [hh,contacts hp]

end Zolotarev.One
