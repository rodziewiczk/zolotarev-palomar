module

public import Proof.SevenEndpoint
public import Proof.Zolotarev.PairMean

@[expose] public section

/-! Order two radii around half of a threshold. A mixed pair with
nonpositive sum has the smaller radius on the positive observation.
The sign at zero is chosen to keep the CDF closed. -/
noncomputable section
namespace Zolotarev.Two
open MeasureTheory Set Real BerryEsseen Match Phase Bridge Truncation

def sign (b x : ℝ) : ℝ := if 0 < x+b then 1 else 0
def mass (μ : Measure ℝ) (b : ℝ) := ∫ x, sign b x ∂μ
def event (b : ℝ) (z : ℝ × ℝ) := 1-closed (-2*b-(z.1+z.2))
def prob (μ : Measure ℝ) (b : ℝ) := ∫ z, event b z ∂μ.prod μ
def G (b : ℝ) := gaussianCDF (√2*b)

structure Test (f : ℝ → ℝ) : Prop where
  meas : Measurable f
  range : ∀ r : ℝ, 0 ≤ r → f r ∈ Icc (0:ℝ) 1
  mono : MonotoneOn f (Ici 0)

def radial (b : ℝ) (f : ℝ → ℝ) (x : ℝ) := f |x+b|
variable {b : ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ] {f : ℝ → ℝ}

@[fun_prop] lemma sign_meas (b : ℝ) : Measurable (sign b) := by
  unfold sign
  exact Measurable.ite (measurableSet_lt measurable_const (by fun_prop))
    measurable_const measurable_const

lemma sign_range (b x : ℝ) : sign b x ∈ Icc (0:ℝ) 1 := by
  unfold sign
  split <;> norm_num

lemma sign_eval (μ : Measure ℝ) [IsProbabilityMeasure μ] (b : ℝ) :
    Eval μ (sign b) (mass μ b) := by
  apply Eval.given
  apply (integrable_const 1).mono' (sign_meas b).aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_nonneg (sign_range b x).1]
  exact (sign_range b x).2

lemma mass_range (μ : Measure ℝ) [IsProbabilityMeasure μ] (b : ℝ) :
    mass μ b ∈ Icc (0:ℝ) 1 := by
  exact ⟨integral_nonneg (fun x => (sign_range b x).1), by
    simpa [mass] using integral_mono (sign_eval μ b).int (integrable_const (1:ℝ))
      (fun x => (sign_range b x).2)⟩

lemma Test.int (ht : Test f) (μ : Measure ℝ) [IsProbabilityMeasure μ] (b : ℝ) :
    Integrable (radial b f) μ := by
  apply (integrable_const 1).mono' (ht.meas.comp (show Measurable (fun x : ℝ => |x+b|)
    by fun_prop)).aestronglyMeasurable
  filter_upwards with x
  rw [Function.comp_apply,Real.norm_eq_abs,abs_of_nonneg (ht.range _ (abs_nonneg _)).1]
  exact (ht.range _ (abs_nonneg _)).2

lemma mixed (ht : Test f) {x y : ℝ} (hx : 0 < x+b) (hy : ¬0 < y+b) :
    radial b f x - radial b f y ≤ event b (x,y) := by
  simp only [event,closed,radial]
  split
  next h =>
    have he : |x+b| ≤ |y+b| := by
      rw [abs_of_pos hx,abs_of_nonpos (not_lt.mp hy)]
      linarith
    linarith [ht.mono (mem_Ici.mpr (abs_nonneg _)) (mem_Ici.mpr (abs_nonneg _)) he]
  next => linarith [(ht.range _ (abs_nonneg (x+b))).2,(ht.range _ (abs_nonneg (y+b))).1]

lemma compare (ht : Test f) (b x y : ℝ) :
    sign b x * sign b y + (sign b x-sign b y)*(radial b f x-radial b f y) ≤ event b (x,y) := by
  unfold sign
  split_ifs with hx hy hy
  · simp only [event,closed,ite_eq_right (by linarith : ¬ 0 ≤ -2*b-(x+y))]
    norm_num
  · linarith only [mixed ht hx hy]
  · have hh : event b (y,x) = event b (x,y) := by simp [event,add_comm]
    linarith only [mixed ht hy hx,hh]
  · simp only [event,closed]
    split <;> norm_num

def weighted (b : ℝ) (f : ℝ → ℝ) (x : ℝ) := sign b x * radial b f x

lemma Test.int_weighted (ht : Test f) (μ : Measure ℝ) [IsProbabilityMeasure μ] (b : ℝ) :
    Integrable (weighted b f) μ := by
  apply (ht.int μ b).mono (((sign_meas b).aestronglyMeasurable).mul
    (ht.int μ b).aestronglyMeasurable)
  filter_upwards with x
  rw [Pi.mul_apply,norm_mul,Real.norm_eq_abs,abs_of_nonneg (sign_range b x).1]
  exact mul_le_of_le_one_left (norm_nonneg _) (sign_range b x).2

lemma event_int (b : ℝ) : Integrable (event b) (μ.prod μ) :=
  (integrable_const 1).sub (closed_int (Y := fun z : ℝ × ℝ => -2*b-(z.1+z.2)) (by fun_prop))

theorem rank (ht : Test f) (μ : Measure ℝ) [IsProbabilityMeasure μ] (b : ℝ) :
    mass μ b^2 + 2*((∫ x, weighted b f x ∂μ) - mass μ b*(∫ x, radial b f x ∂μ)) ≤ prob μ b := by
  have hp := sign_eval μ b
  have hf := Eval.given (ht.int μ b)
  have hw := Eval.given (ht.int_weighted μ b)
  have ho : Eval μ (fun _ => 1) 1 := Eval.one
  have he := (hp.prod hp).add (((hw.prod ho).add (ho.prod hw)).sub
    ((hp.prod hf).add (hf.prod hp)))
  apply le_trans _ (integral_mono he.int (event_int b) (fun z => by
    simp only [weighted,mul_one,one_mul]
    linarith only [compare ht b z.1 z.2]))
  rw [he.val]
  exact le_of_eq (by ring)

end Zolotarev.Two
