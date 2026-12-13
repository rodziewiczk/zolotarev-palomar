module

public import Proof.PolarTurn

@[expose] public section

/-! Regular second-order coordinates for the projected Fourier vector.
Here X is squared normalized frequency and Y is squared lattice frequency. -/
noncomputable section
namespace Zolotarev.Projection
open Real Set
variable {v y p z : ℝ}
open Seven.Comparison BerryEsseen
open Seven.Direct (gen phaseAt)
variable {u s w : ℝ} {n : ℕ}

def baseline (s d X : ℝ) := (1-s) + d*X/3 - 5/8
def realErr (s Y D G r h k j l : ℝ) :=
  2*k - G*(1-s+2*h) -
    r*((1-s)*j*h^2 + (1-s)*D*h*(1-Y*h^2*l) + 2*l*h^3)
def imagErr (s X Y D G r h j l : ℝ) :=
  (2+X)/24 - 2*G -
    r*(2*j*h^2+(1-s)*D*(1-Y*h^2*j)+(1-s)*h*(1-Y*h^2*l))

variable {D G r h k j l X d : ℝ}

lemma turn_re (K : ℂ) (ha : K.re = 1-s) (hb : K.im = 2/y-(1-s)*y*D)
    (hy : 0 < y) (hr : 1-r = y^2*G) (hh : h = d*X/6+y^2*k)
    (hc : cos (y*h) = 1-y^2*h^2*j) (hs : sin (y*h) = y*h*(1-y^2*h^2*l)) :
    (K * (↑r*turn (-(y*h)))).re - 5/8 =
      baseline s d X + y^2*realErr s (y^2) D G r h k j l := by
  simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,turn,
    Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im,cos_neg,sin_neg,ha,hb,hc,hs]
  unfold baseline realErr
  field_simp
  linear_combination -24*y*(1-s+2*h)*hr + 48*y*hh

lemma turn_im (K : ℂ) (ha : K.re = 1-s) (hb : K.im = 2/y-(1-s)*y*D)
    (hy : 0 < y) (hr : 1-r = y^2*G)
    (hc : cos (y*h) = 1-y^2*h^2*j) (hs : sin (y*h) = y*h*(1-y^2*h^2*l)) :
    (K * (↑r*turn (-(y*h)))).im - (2/y-y*(2+X)/24) =
      y*imagErr s X (y^2) D G r h j l := by
  simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,turn,
    Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im,cos_neg,sin_neg,ha,hb,hc,hs]
  unfold imagErr
  field_simp
  linear_combination -48*hr

end Zolotarev.Projection
