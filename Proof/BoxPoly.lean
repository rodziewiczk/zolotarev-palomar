module

public import Proof.BoxCoeffs

@[expose] public section

/-! Bound the phase and the logarithmic amplitude on a panel. -/
namespace Zolotarev.Projection
open Real Seven.FP
variable {v y z X d Y : ℝ} {I J A B : Box}

def Box.logP (I J : Box) :=
  let rem : Box := ⟨0,340000,180000⟩
  I.c4.add ((I.c6.add ((I.c8.add (rem.scale J)).scale J)).scale J)

def Box.argP (I J : Box) :=
  let rem : Box := ⟨0,4100000,600000⟩
  I.d5.add ((I.d7.add (rem.scale J)).scale J)

lemma Enc.logP (h : Enc (1-4*v) I) (hp : 0 ≤ 1-4*v)
    (hy : Enc Y J) (hz : 0 ≤ Y) (ha : z ∈ Set.Icc (-0.000018:ℝ) 0.000016) :
    Enc (logPoly v z Y) (I.logP J) := by
  have he : Enc z ⟨0,340000,180000⟩ := by
    constructor <;> norm_num [val,M] <;> linarith [ha.1,ha.2]
  have hc := (h.c4 hp).add (((h.c6 hp).add (((h.c8 hp).add
    (he.scale hy hz)).scale hy hz)).scale hy hz)
  unfold logPoly
  convert hc using 1
  · ring
  · rfl

lemma Enc.argP (h : Enc (1-4*v) I) (hp : 0 ≤ 1-4*v)
    (hy : Enc Y J) (hz : 0 ≤ Y) (ha : z ∈ Set.Icc (-0.00006:ℝ) 0.00035) :
    Enc (argPoly v z Y) (I.argP J) := by
  have he : Enc z ⟨0,4100000,600000⟩ := by
    constructor <;> norm_num [val,M] <;> linarith [ha.1,ha.2]
  have hc := (h.d5 hp).add (((h.d7 hp).add (he.scale hy hz)).scale hy hz)
  unfold argPoly
  convert hc using 1
  · ring
  · rfl

lemma exp_start (hv : v ∈ Set.Icc (0.13:ℝ) (1/4)) (hy : Y ∈ Set.Icc (0:ℝ) 4)
    (hx : X ∈ Set.Icc (0:ℝ) 144) (ha : -0.000018 ≤ z) :
    -512 ≤ Y*(logPoly v z Y*X) := by
  have he := mul_le_mul_of_nonneg_right (log_low hv hy ha) hx.1
  have hf := mul_le_mul_of_nonneg_left he hy.1
  linarith only [hf,mul_le_mul hy.2 hx.2 hx.1 (by norm_num : (0:ℝ) ≤ 4)]

end Zolotarev.Projection
