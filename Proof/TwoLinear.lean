module

public import Proof.TwoCentral

@[expose] public section

noncomputable section
namespace Zolotarev.Two
open MeasureTheory Set Real BerryEsseen Bridge Cut Truncation Match

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {b a' c : ℝ}

def excess (x : ℝ) := (|x|-1)^2*(|x|+1/2)
def linearTest (a' r : ℝ) := min 1 (a'*r)
def meanRad (μ : Measure ℝ) (b : ℝ) := ∫ x, |x+b| ∂μ

lemma shift_int (hm : Standard μ) (b : ℝ) :
    Eval μ (fun x => |x+b|) (meanRad μ b) :=
  Eval.given (hm.int_id.add (integrable_const b)).abs

lemma excess_eval (hm : Standard μ) : Eval μ excess (ρ μ-1) := by
  have hc : Eval μ (fun x => |x|^3) (ρ μ) := Eval.given hm.third
  have hs : Eval μ (fun x => x^2) 1 := ⟨hm.int_sq,hm.second⟩
  have ho : Eval μ (fun _ => 1) 1 := Eval.one
  refine ((hc.sub (hs.scale (3/2))).add (ho.scale (1/2))).congr ?_ (by ring)
  intro x
  rw [excess,← sq_abs x]
  ring

lemma linear_ok (ha : 0 ≤ a') : Test (linearTest a') := by
  refine ⟨by unfold linearTest;fun_prop,?_,?_⟩
  · intro r hr
    exact ⟨le_min zero_le_one (mul_nonneg ha hr),min_le_left _ _⟩
  · intro x _ y _ hxy
    exact min_le_min le_rfl (mul_le_mul_of_nonneg_left hxy ha)

lemma mass_mem (μ : Measure ℝ) [IsProbabilityMeasure μ] (b : ℝ) :
    mass μ b ∈ Icc (0:ℝ) 1 := by
  have ho : Eval μ (fun _ => 1) 1 := Eval.one
  have hh := integral_mono (sign_eval μ b).int ho.int (fun x => (sign_range b x).2)
  rw [ho.val] at hh
  exact ⟨integral_nonneg (fun x => (sign_range b x).1),hh⟩

lemma linear_point (p : ℝ) (hp : p ∈ Icc (0:ℝ) 1) (hc : 0 ≤ c)
    (h : ∀ x : ℝ, 2*(1-p)*(a'*(x+b)-1) ≤ c*excess x) (x : ℝ) :
    a'*(x+b)+(1-2*p)*a'*|x+b|-c*excess x ≤
    2*(sign b x-p)*radial b (linearTest a') x := by
  have hd : 0 ≤ c*excess x := by unfold excess;positivity
  unfold sign radial linearTest
  split
  next hx =>
    rw [abs_of_pos hx]
    rcases le_total 1 (a'*(x+b)) with he|he
    · rw [min_eq_left he]
      linarith only [h x]
    rw [min_eq_right he]
    linarith only [hd]
  next hx =>
    rw [abs_of_nonpos (not_lt.mp hx)]
    linarith only [hd,mul_le_mul_of_nonneg_left (min_le_right 1 (a'*(-(x+b)))) hp.1]

theorem linear_rank (hm : Standard μ) (ha : 0 ≤ a') (hc : 0 ≤ c)
    (h : ∀ x : ℝ, 2*(1-mass μ b)*(a'*(x+b)-1) ≤ c*excess x) :
    mass μ b^2 + a'*b + (1-2*mass μ b)*a'*meanRad μ b - c*(ρ μ-1) ≤ prob μ b := by
  have ht := linear_ok ha
  have ho : Eval μ (fun _ => 1) 1 := Eval.one
  have hx : Eval μ (fun x => x) 0 := ⟨hm.int_id,hm.mean⟩
  have hl := ((((hx.add (ho.scale b)).scale a').add
    ((shift_int hm b).scale ((1-2*mass μ b)*a')))).sub ((excess_eval hm).scale c)
  have hr := ((Eval.given (ht.int_weighted μ b)).sub
    ((Eval.given (ht.int μ b)).scale (mass μ b))).scale 2
  have he := integral_mono hl.int hr.int (fun x => by
    unfold weighted
    linarith only [linear_point _ (mass_mem μ b) hc h x])
  rw [hl.val,hr.val] at he
  linarith only [he,rank ht μ b]

end Zolotarev.Two
