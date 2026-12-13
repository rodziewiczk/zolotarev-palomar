module

public import Proof.TwoCubicRank

@[expose] public section

noncomputable section
namespace Zolotarev.Two
open MeasureTheory Set Real BerryEsseen Bridge Cut Truncation Match

namespace Cubic

def numerator (b p x : ℝ) :=
  x^2*(p^2 + b^3/4 + (0.75*b^2-x^2/4)*b + (-0.75*b+x/2)*(1+b^2)) +
    k b p*(2*x*b-1-b^2)

lemma value_id (b p : ℝ) {x : ℝ} (hx : 0 < x) :
    value b p x * x^2 = numerator b p x := by
  unfold value L Q A M numerator
  field_simp
  ring

def parabola (b : ℝ) := 0.654+0.522*(b-0.28)-(b-0.28)^2/8

set_option maxHeartbeats 1200000 in
lemma local_gauss {b : ℝ} (hb : b ∈ Icc (0.28:ℝ) 0.71) :
    G b ≤ parabola b := by
  apply (G_upper (show 0 ≤ b by linarith [hb.1])).trans
  unfold upperG primitive parabola
  obtain ⟨hl,hu⟩ := hb
  let j := b-0.28
  have hj : 0 ≤ j := by unfold j;linarith
  have he (n : ℕ) := mul_nonneg (pow_nonneg hj n) (show 0 ≤ 0.71-0.28-j by unfold j;linarith)
  rw [show b = 0.28+j by unfold j;ring]
  linarith only [he 0,pow_nonneg hj 1,he 1,pow_nonneg hj 2,he 2,pow_nonneg hj 3,
    he 3,pow_nonneg hj 4,he 4,pow_nonneg hj 5,he 5,pow_nonneg hj 6,
    he 6,pow_nonneg hj 7,he 7,pow_nonneg hj 8,he 8,pow_nonneg hj 9]

variable {b p : ℝ}

lemma coordinates (hb : b ∈ Icc (0.28:ℝ) 1.04) (hp : p ≤ 1/2)
    (hx : affine b p ≤ 2.2) :
    ∃ t z : ℝ, 0 ≤ t ∧ 0 ≤ z ∧ 0 ≤ 1-t-z ∧
      b = 0.28+3/7*t ∧ p = (1-2/3*z)/2 := by
  refine ⟨7/3*(b-0.28),1.5*delta p,?_⟩
  unfold affine delta at hx
  unfold delta
  refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith [hb.1]

set_option maxHeartbeats 2000000 in
theorem good_affine (hb : b ∈ Icc (0.28:ℝ) 1.04) (hp : 0 < p) (hu : p ≤ 1/2)
    (hx : affine b p ≤ 2.2) : Good b p (affine b p) := by
  obtain ⟨t,z,ht,hz,hw,hb',hp'⟩ := coordinates hb hu hx
  have hn : 0 < affine b p := by unfold affine delta;linarith [hb.1]
  have nn (i j k : ℕ) := mul_nonneg (mul_nonneg (pow_nonneg ht i)
    (pow_nonneg hz j)) (pow_nonneg hw k)
  have he : -0.52*delta p ≤ M b p (affine b p) := by
    rw [M,← sub_le_iff_le_add',le_div_iff₀ (by positivity)]
    rw [hb',hp']
    unfold k affine delta
    linarith only [nn 0 0 3, nn 0 1 2, nn 0 2 1, nn 0 3 0,
    nn 1 0 2, nn 1 1 1, nn 1 2 0,
    nn 2 0 1, nn 2 1 0,
    nn 3 0 0]
  refine ⟨hb,hp,hu,hn,?_,he,?_⟩
  · rw [A,← sub_le_iff_le_add',le_div_iff₀ hn,hb',hp']
    unfold k affine delta
    linarith only [nn 0 0 3, nn 0 1 2, nn 0 2 1, nn 0 3 0,
    nn 1 0 2, nn 1 1 1, nn 1 2 0,
    nn 2 0 1, nn 2 1 0,
    nn 3 0 0]
  · unfold affine at hx
    linarith [hb.1]

set_option maxHeartbeats 4000000 in
theorem affine_value (hb : b ∈ Icc (0.28:ℝ) 1.04) (hp : 0 < p) (hu : p ≤ 1/2)
    (hx : affine b p ≤ 2.2) : G b ≤ value b p (affine b p) := by
  obtain ⟨t,z,ht,hz,hw,hb',hp'⟩ := coordinates hb hu hx
  have hn := (good_affine hb hp hu hx).xp
  have nn (i j k : ℕ) := mul_nonneg (mul_nonneg (pow_nonneg ht i)
    (pow_nonneg hz j)) (pow_nonneg hw k)
  have hg := local_gauss (show b ∈ Icc (0.28:ℝ) 0.71 from ⟨hb.1,by linarith⟩)
  apply hg.trans
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hn)
  rw [value_id _ _ hn,hb',hp']
  unfold numerator k affine delta parabola
  linarith only [nn 0 0 5, nn 0 1 4, nn 0 2 3, nn 0 3 2, nn 0 4 1, nn 0 5 0,
    nn 1 0 4, nn 1 1 3, nn 1 2 2, nn 1 3 1, nn 1 4 0,
    nn 2 0 3, nn 2 1 2, nn 2 2 1, nn 2 3 0,
    nn 3 0 2, nn 3 1 1, nn 3 2 0,
    nn 4 0 1, nn 4 1 0,
    nn 5 0 0]

end Cubic

end Zolotarev.Two
