module

public import Proof.TwoContact

@[expose] public section

noncomputable section
namespace Zolotarev.Two
open MeasureTheory Set Real BerryEsseen Bridge Cut Truncation Match

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {b : ℝ}

lemma mean_Y_sq (hm : Standard μ) (b : ℝ) :
    Eval μ (fun x => Y b x ^ 2) 1 := by
  have h₂ : Eval μ (fun x => x^2) 1 := ⟨hm.int_sq,hm.second⟩
  have h₁ : Eval μ (fun x => x) 0 := ⟨hm.int_id,hm.mean⟩
  have h₀ : Eval μ (fun _ => 1) 1 := Eval.one
  refine (((h₂.add (h₁.scale (2*b))).add (h₀.scale (b^2))).scale (1/R b^2)).congr ?_ ?_
  · intro x
    rw [Y,div_pow,sq_abs]
    ring
  · rw [radius]
    field_simp
    ring

/-- Linearize the squared error directly at the difference of the true and
comparison masses. This cancels the term in the rank bound containing the
unknown mean of the test. -/
theorem center (hm : Standard μ) (hb : b ∈ Icc (0:ℝ) 0.28) :
    atom b^2+cost*third b ≤ prob μ b+cost*ρ μ := by
  have ht : Test (radialTest b) := (Params.of_b hb).admissible (rpos b)
  have ho : Eval μ (fun _ => 1) 1 := Eval.one
  have hx : Eval μ (fun x => x) 0 := ⟨hm.int_id,hm.mean⟩
  have hy := mean_Y_sq hm b
  have hf := Eval.given (ht.int μ b)
  have hw := Eval.given (ht.int_weighted μ b)
  have hc : Eval μ (fun x => |x|^3) (ρ μ) := Eval.given hm.third
  let v := mass μ b-atom b
  have hl := ((hf.sub ((ho.add hy).scale (atom b/2))).scale (2*v)).sub
    (((ho.scale 2).add hy).scale (v^2/3))
  have hr := ((((hc.scale cost).add ((hw.sub (hf.scale (atom b))).scale 2)).sub
    (ho.scale (cost*third b))).sub (hx.scale (slope (u b) (K b)/R b))).sub
      ((hy.sub ho).scale (curve (u b) (K b)))
  have he := integral_mono hl.int hr.int (fun x => by
    have hh := contact hb x v
    rw [cubic_eq,cost_eq,weight] at hh
    unfold weighted
    simp only [div_eq_mul_inv] at hh ⊢
    linarith only [hh])
  rw [hl.val,hr.val] at he
  unfold v at he
  linarith only [he,rank ht μ b]

theorem central (hb : b ∈ Icc (0:ℝ) 0.28) : Lower cost b := by
  intro P hP
  exact (central_reference hb).trans (center (standard_iff.mp hP) hb)

end Zolotarev.Two
