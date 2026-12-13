module

public import Proof.ArcArea

@[expose] public section

/-! Charges in the two coordinates. Each of the two tangents for
four observations is valid on the whole initial window. -/

noncomputable section
namespace Zolotarev.Arc

open MeasureTheory Set Real BerryEsseen Seven.Direct Seven.Comparison
open Seven.Direct.Grid

variable {s x : ℝ} {a k : ℕ}


open Match Phase Band
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {H : ℝ}

open Frequency

def cheap (m : Model) (x : ℝ) :=
  (m.offset:ℝ)/output - 1 - ((m.quad:ℝ)/output)*(1/4-x)

lemma cheap_actual (m : Model) (p : ℝ) : cheap m ((p-1/2)^2) = quadratic m p := by
  unfold cheap quadratic
  ring

def three : Model := ⟨3,1531614250,1311015000,by decide,by decide,by decide⟩

set_option maxHeartbeats 800000 in
lemma three_curve (hx : x ∈ Icc (0:ℝ) 0.032) :
    third 0 (1/4-x) ≤ curve (base 0.229871 0.495 + 2*0.004975^2 - 0.2038605) (slope 0.229871 0.495 - 4*0.004975 - 1.3110150) 2 x := by
  rcases le_total x 0.006 with hr|hl0
  · exact third_segment 0 (a₀ := (base 0.229871 0.495 + 2*0.004975^2 - 0.2038605))
      (a₁ := (slope 0.229871 0.495 - 4*0.004975 - 1.3110150)) (a₂ := 2) (t := 0.0047793)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (bound0.trans (by norm_num [Seven.Direct.tangent,base,slope]))
      (bound1.trans (by norm_num [Seven.Direct.tangent,base,slope]))
      ⟨hx.1,hr⟩
  rcases le_total x 0.016 with hr|hl1
  · exact third_segment 0 (a₀ := (base 0.229871 0.495 + 2*0.004975^2 - 0.2038605))
      (a₁ := (slope 0.229871 0.495 - 4*0.004975 - 1.3110150)) (a₂ := 2) (t := 0.006)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (bound1.trans (by norm_num [Seven.Direct.tangent,base,slope]))
      (bound2.trans (by norm_num [Seven.Direct.tangent,base,slope]))
      ⟨hl0,hr⟩
  exact third_segment 0 (a₀ := (base 0.229871 0.495 + 2*0.004975^2 - 0.2038605))
    (a₁ := (slope 0.229871 0.495 - 4*0.004975 - 1.3110150)) (a₂ := 2) (t := 0.016)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (bound2.trans (by norm_num [Seven.Direct.tangent,base,slope]))
    (bound3.trans (by norm_num [Seven.Direct.tangent,base,slope]))
    ⟨hl1,hx.2⟩

lemma three_price (hm : Standard μ) (H : ℝ) (hx : (p μ-1/2)^2 ≤ 0.032) :
    tail 3 μ H + quadratic three (p μ) ≤ 0.229871*B μ := by
  have hh := matched_reserve (c := 0.229871) (t := 0.495) hm
    (by norm_num) (by constructor <;> norm_num)
  have he := three_curve ⟨sq_nonneg _,hx⟩
  have ha : r μ ^ 2 = 1/4-(p μ-1/2)^2 := by
    rw [hm.r_sq,show q μ=1-p μ by linarith [hm.p_add_q]]
    ring
  rw [← ha,curve] at he
  rw [← cheap_actual,show (3:ℕ) = sampleSize 0 from rfl,third_eq 0 hm]
  norm_num [cheap,three,output]
  linarith only [hh,he]

def right : Model := ⟨4,1465543850,1158293000,by decide,by decide,by decide⟩
def rightF : Model := ⟨4,1510793050,1254690600,by decide,by decide,by decide⟩

set_option maxHeartbeats 800000 in
lemma right_curve (hx : x ∈ Icc (0:ℝ) 0.04) :
    third 1 (1/4-x) ≤ curve (base 0.19754 0.488 + 2*0.011856^2 - 0.1759706) (slope 0.19754 0.488 - 4*0.011856 - 1.1582930) 2 x := by
  rcases le_total x 0.01 with hr|hl4
  · exact third_segment 1 (a₀ := (base 0.19754 0.488 + 2*0.011856^2 - 0.1759706))
      (a₁ := (slope 0.19754 0.488 - 4*0.011856 - 1.1582930)) (a₂ := 2) (t := 0.0088121)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (bound4.trans (by norm_num [Seven.Direct.tangent,base,slope]))
      (bound5.trans (by norm_num [Seven.Direct.tangent,base,slope]))
      ⟨hx.1,hr⟩
  rcases le_total x 0.014 with hr|hl5
  · exact third_segment 1 (a₀ := (base 0.19754 0.488 + 2*0.011856^2 - 0.1759706))
      (a₁ := (slope 0.19754 0.488 - 4*0.011856 - 1.1582930)) (a₂ := 2) (t := 0.0118707)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (bound5.trans (by norm_num [Seven.Direct.tangent,base,slope]))
      (bound6.trans (by norm_num [Seven.Direct.tangent,base,slope]))
      ⟨hl4,hr⟩
  rcases le_total x 0.018 with hr|hl6
  · exact third_segment 1 (a₀ := (base 0.19754 0.488 + 2*0.011856^2 - 0.1759706))
      (a₁ := (slope 0.19754 0.488 - 4*0.011856 - 1.1582930)) (a₂ := 2) (t := 0.014)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (bound6.trans (by norm_num [Seven.Direct.tangent,base,slope]))
      (bound7.trans (by norm_num [Seven.Direct.tangent,base,slope]))
      ⟨hl5,hr⟩
  rcases le_total x 0.022 with hr|hl7
  · exact third_segment 1 (a₀ := (base 0.19754 0.488 + 2*0.011856^2 - 0.1759706))
      (a₁ := (slope 0.19754 0.488 - 4*0.011856 - 1.1582930)) (a₂ := 2) (t := 0.018)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (bound7.trans (by norm_num [Seven.Direct.tangent,base,slope]))
      (bound8.trans (by norm_num [Seven.Direct.tangent,base,slope]))
      ⟨hl6,hr⟩
  rcases le_total x 0.029 with hr|hl8
  · exact third_segment 1 (a₀ := (base 0.19754 0.488 + 2*0.011856^2 - 0.1759706))
      (a₁ := (slope 0.19754 0.488 - 4*0.011856 - 1.1582930)) (a₂ := 2) (t := 0.022)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (bound8.trans (by norm_num [Seven.Direct.tangent,base,slope]))
      (bound9.trans (by norm_num [Seven.Direct.tangent,base,slope]))
      ⟨hl7,hr⟩
  exact third_segment 1 (a₀ := (base 0.19754 0.488 + 2*0.011856^2 - 0.1759706))
    (a₁ := (slope 0.19754 0.488 - 4*0.011856 - 1.1582930)) (a₂ := 2) (t := 0.029)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (bound9.trans (by norm_num [Seven.Direct.tangent,base,slope]))
    (bound10.trans (by norm_num [Seven.Direct.tangent,base,slope]))
    ⟨hl8,hx.2⟩

lemma right_price (hm : Standard μ) (H : ℝ) (hx : (p μ-1/2)^2 ≤ 0.04) :
    tail 4 μ H + quadratic right (p μ) ≤ 0.19754*B μ := by
  have hh := matched_reserve (c := 0.19754) (t := 0.488) hm
    (by norm_num) (by constructor <;> norm_num)
  have he := right_curve ⟨sq_nonneg _,hx⟩
  have ha : r μ ^ 2 = 1/4-(p μ-1/2)^2 := by
    rw [hm.r_sq,show q μ=1-p μ by linarith [hm.p_add_q]]
    ring
  rw [← ha,curve] at he
  rw [← cheap_actual,show (4:ℕ) = sampleSize 1 from rfl,third_eq 1 hm]
  norm_num [cheap,right,output]
  linarith only [hh,he]

lemma right_full (hm : Standard μ) : quadratic rightF (p μ) ≤ 0.19754*B μ := by
  have hh := matched_reserve (c := 0.19754) (t := 0.488) hm
    (by norm_num) (by constructor <;> norm_num)
  rw [← cheap_actual]
  norm_num [base,slope,cheap,rightF,output] at hh ⊢
  linarith only [hh,sq_nonneg (p μ-1/2),sq_nonneg ((p μ-1/2)^2-0.011856)]

def left : Model := ⟨4,1476463900,1204916000,by decide,by decide,by decide⟩
def leftF : Model := ⟨4,1522493250,1304644200,by decide,by decide,by decide⟩

set_option maxHeartbeats 800000 in
lemma left_curve (hx : x ∈ Icc (0:ℝ) 0.04) :
    third 1 (1/4-x) ≤ curve (base 0.19754 0.48 + 2*0.019600^2 - 0.1752349) (slope 0.19754 0.48 - 4*0.019600 - 1.2049160) 2 x := by
  rcases le_total x 0.01 with hr|hl4
  · exact third_segment 1 (a₀ := (base 0.19754 0.48 + 2*0.019600^2 - 0.1752349))
      (a₁ := (slope 0.19754 0.48 - 4*0.019600 - 1.2049160)) (a₂ := 2) (t := 0.01)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (bound4.trans (by norm_num [Seven.Direct.tangent,base,slope]))
      (bound5.trans (by norm_num [Seven.Direct.tangent,base,slope]))
      ⟨hx.1,hr⟩
  rcases le_total x 0.014 with hr|hl5
  · exact third_segment 1 (a₀ := (base 0.19754 0.48 + 2*0.019600^2 - 0.1752349))
      (a₁ := (slope 0.19754 0.48 - 4*0.019600 - 1.2049160)) (a₂ := 2) (t := 0.014)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (bound5.trans (by norm_num [Seven.Direct.tangent,base,slope]))
      (bound6.trans (by norm_num [Seven.Direct.tangent,base,slope]))
      ⟨hl4,hr⟩
  rcases le_total x 0.018 with hr|hl6
  · exact third_segment 1 (a₀ := (base 0.19754 0.48 + 2*0.019600^2 - 0.1752349))
      (a₁ := (slope 0.19754 0.48 - 4*0.019600 - 1.2049160)) (a₂ := 2) (t := 0.018)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (bound6.trans (by norm_num [Seven.Direct.tangent,base,slope]))
      (bound7.trans (by norm_num [Seven.Direct.tangent,base,slope]))
      ⟨hl5,hr⟩
  rcases le_total x 0.022 with hr|hl7
  · exact third_segment 1 (a₀ := (base 0.19754 0.48 + 2*0.019600^2 - 0.1752349))
      (a₁ := (slope 0.19754 0.48 - 4*0.019600 - 1.2049160)) (a₂ := 2) (t := 0.0196401)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (bound7.trans (by norm_num [Seven.Direct.tangent,base,slope]))
      (bound8.trans (by norm_num [Seven.Direct.tangent,base,slope]))
      ⟨hl6,hr⟩
  rcases le_total x 0.029 with hr|hl8
  · exact third_segment 1 (a₀ := (base 0.19754 0.48 + 2*0.019600^2 - 0.1752349))
      (a₁ := (slope 0.19754 0.48 - 4*0.019600 - 1.2049160)) (a₂ := 2) (t := 0.022)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (bound8.trans (by norm_num [Seven.Direct.tangent,base,slope]))
      (bound9.trans (by norm_num [Seven.Direct.tangent,base,slope]))
      ⟨hl7,hr⟩
  exact third_segment 1 (a₀ := (base 0.19754 0.48 + 2*0.019600^2 - 0.1752349))
    (a₁ := (slope 0.19754 0.48 - 4*0.019600 - 1.2049160)) (a₂ := 2) (t := 0.029)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (bound9.trans (by norm_num [Seven.Direct.tangent,base,slope]))
    (bound10.trans (by norm_num [Seven.Direct.tangent,base,slope]))
    ⟨hl8,hx.2⟩

lemma left_price (hm : Standard μ) (H : ℝ) (hx : (p μ-1/2)^2 ≤ 0.04) :
    tail 4 μ H + quadratic left (p μ) ≤ 0.19754*B μ := by
  have hh := matched_reserve (c := 0.19754) (t := 0.48) hm
    (by norm_num) (by constructor <;> norm_num)
  have he := left_curve ⟨sq_nonneg _,hx⟩
  have ha : r μ ^ 2 = 1/4-(p μ-1/2)^2 := by
    rw [hm.r_sq,show q μ=1-p μ by linarith [hm.p_add_q]]
    ring
  rw [← ha,curve] at he
  rw [← cheap_actual,show (4:ℕ) = sampleSize 1 from rfl,third_eq 1 hm]
  norm_num [cheap,left,output]
  linarith only [hh,he]

lemma left_full (hm : Standard μ) : quadratic leftF (p μ) ≤ 0.19754*B μ := by
  have hh := matched_reserve (c := 0.19754) (t := 0.48) hm
    (by norm_num) (by constructor <;> norm_num)
  rw [← cheap_actual]
  norm_num [base,slope,cheap,leftF,output] at hh ⊢
  linarith only [hh,sq_nonneg (p μ-1/2),sq_nonneg ((p μ-1/2)^2-0.019600)]

end Zolotarev.Arc
