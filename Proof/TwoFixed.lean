module

public import Proof.TwoTriangle

@[expose] public section

noncomputable section
namespace Zolotarev.Two
open MeasureTheory Set Real BerryEsseen Bridge Cut Truncation Match

namespace Cubic

variable {b p : ℝ}

theorem good_fixed (hb : b ∈ Icc (0.28:ℝ) 1.04) (hp : 0 < p) (hu : p ≤ 1/2)
    (hx : 2.2 ≤ affine b p) : Good b p 2.2 := by
  obtain ⟨hl,hr⟩ := hb
  have he := sub_nonneg.mpr hr
  have hn := sub_nonneg.mpr hl
  have h₁ := mul_nonneg hn he
  have h₂ := mul_nonneg (sq_nonneg (b-0.28)) he
  unfold affine at hx
  refine ⟨⟨hl,hr⟩,hp,hu,by norm_num,?_,?_,?_⟩
  · unfold A k
    field_simp
    linarith only [hx,mul_nonneg (sq_nonneg (b-0.68)) he,
      sq_nonneg (b-0.68),sq_nonneg (b-0.7),sq_nonneg (b-0.66),he,hn]
  · unfold M k
    field_simp
    linarith only [hx,h₁,h₂,hn,he]
  · unfold M k
    field_simp
    linarith only [hx,h₁,h₂,hn,he]

def preferred (b : ℝ) := (2*2.2*b-1-b^2)/2.2^2

lemma fixed_min (b p : ℝ) : value b (preferred b) 2.2 ≤ value b p 2.2 := by
  have hh : value b p 2.2 = value b (preferred b) 2.2 + (p-preferred b)^2 := by
    unfold value L Q A M k delta preferred
    ring
  exact hh.symm ▸ le_add_of_nonneg_right (sq_nonneg (p-preferred b))

set_option maxHeartbeats 1500000 in
lemma first (hb : b ∈ Icc (0.28:ℝ) 0.605) : upperG b ≤ value b (preferred b) 2.2 := by
  unfold value L Q A M k delta preferred upperG primitive
  obtain ⟨hl,hu⟩ := hb
  let j := 0.605-b
  have hj : 0 ≤ j := by unfold j;linarith
  have he (n : ℕ) := mul_nonneg (pow_nonneg hj n) (show 0 ≤ 0.605-0.28-j by unfold j;linarith)
  rw [show b = 0.605-j by unfold j;ring]
  field_simp
  linarith only [he 0,pow_nonneg hj 1,he 1,pow_nonneg hj 2,he 2,pow_nonneg hj 3,
    he 3,pow_nonneg hj 4,he 4,pow_nonneg hj 5,he 5,pow_nonneg hj 6,
    he 6,pow_nonneg hj 7,he 7,pow_nonneg hj 8,he 8,pow_nonneg hj 9]

set_option maxHeartbeats 1500000 in
lemma last (hb : b ∈ Icc (0.605:ℝ) 1.04) : upperG b ≤ value b (preferred b) 2.2 := by
  unfold value L Q A M k delta preferred upperG primitive
  obtain ⟨hl,hu⟩ := hb
  let j := b-0.605
  have hj : 0 ≤ j := by unfold j;linarith
  have he (n : ℕ) := mul_nonneg (pow_nonneg hj n) (show 0 ≤ 1.04-0.605-j by unfold j;linarith)
  rw [show b = 0.605+j by unfold j;ring]
  field_simp
  linarith only [he 0,pow_nonneg hj 1,he 1,pow_nonneg hj 2,he 2,pow_nonneg hj 3,
    he 3,pow_nonneg hj 4,he 4,pow_nonneg hj 5,he 5,pow_nonneg hj 6,
    he 6,pow_nonneg hj 7,he 7,pow_nonneg hj 8,he 8,pow_nonneg hj 9]

theorem fixed_value (hb : b ∈ Icc (0.28:ℝ) 1.04) (p : ℝ) : G b ≤ value b p 2.2 := by
  apply (G_upper (show 0 ≤ b by linarith [hb.1])).trans
  refine le_trans ?_ (fixed_min b p)
  rcases le_total b 0.605 with h|h
  · exact first ⟨hb.1,h⟩
  exact last ⟨h,hb.2⟩

end Cubic

end Zolotarev.Two
