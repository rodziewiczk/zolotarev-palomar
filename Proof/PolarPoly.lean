module

public import Proof.PolarData
public import Proof.PolarTaylor

@[expose] public section

/-! The two logarithmic Taylor polynomials in the squared angle.
The last coefficient in each polynomial is left free. -/
noncomputable section
namespace Zolotarev.Projection
open Real Set
variable {v y p z : ℝ}

def c4 (v : ℝ) := (6*v-1)/24
def c6 (v : ℝ) := (1-30*v+120*v^2)/720
def c8 (v : ℝ) := -(1-126*v+1680*v^2-5040*v^3)/40320
def d5 (v : ℝ) := (12*v-1)/120
def d7 (v : ℝ) := (1-60*v+360*v^2)/5040

def logPoly (v a z : ℝ) := c4 v + c6 v*z + c8 v*z^2 + a*z^3
def argPoly (v a z : ℝ) := d5 v + d7 v*z + a*z^2

def logSlope (v a z : ℝ) := 1+4*c4 v*z+6*c6 v*z^2+8*c8 v*z^3+10*a*z^4
def argSlope (v a z : ℝ) := 1/2+5*d5 v*z+7*d7 v*z^2+9*a*z^3

def coL (z : ℝ) := z/2-z^2/24+z^3/720-z^4/40320
def coU (z : ℝ) := coL z+z^5/3628800
def siU (z : ℝ) := 1-z/6+z^2/120-z^3/5040+z^4/362880
def siL (z : ℝ) := siU z-z^5/39916800

lemma co_bounds (hy : 0 ≤ y) : 1-cos y ∈ Icc (coL (y^2)) (coU (y^2)) := by
  constructor
  · unfold coL
    linarith only [actual8 hy]
  · unfold coU coL
    linarith only [actual10 hy]

lemma si_bounds (hy : 0 ≤ y) : sin y ∈ Icc (y*siL (y^2)) (y*siU (y^2)) := by
  constructor
  · unfold siL siU
    linarith only [actual11 hy]
  · unfold siU
    linarith only [actual9 hy]

lemma log_deriv (v a y : ℝ) :
    HasDerivAt (fun x => x^4*logPoly v a (x^2)) (y*(logSlope v a (y^2)-1)) y := by
  let h := hasDerivAt_id' y
  have hh := h.pow 2
  unfold logPoly logSlope
  convert (h.pow 4).mul ((((hh.const_mul (c6 v)).const_add (c4 v)).add
    ((hh.pow 2).const_mul (c8 v))).add ((hh.pow 3).const_mul a)) using 1
  norm_num
  ring

lemma arg_deriv (v a y : ℝ) :
    HasDerivAt (fun x => x^3*(1/6+x^2*argPoly v a (x^2))) (y^2*argSlope v a (y^2)) y := by
  let h := hasDerivAt_id' y
  have hh := h.pow 2
  unfold argPoly argSlope
  convert (h.pow 3).mul ((hh.mul (((hh.const_mul (d7 v)).const_add (d5 v)).add
    ((hh.pow 2).const_mul a))).const_add (1/6:ℝ)) using 1
  norm_num
  ring

end Zolotarev.Projection
