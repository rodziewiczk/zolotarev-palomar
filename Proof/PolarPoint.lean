module

public import Proof.PolarNorm
public import Proof.ProjectReduction

@[expose] public section

/-! Exact normalization on the arc up to two radians. -/
noncomputable section
namespace Zolotarev.Projection
open Real Set
variable {v y p z : ℝ}
open Seven.Comparison BerryEsseen
open Seven.Direct (gen phaseAt)
variable {u s w : ℝ} {n : ℕ}

structure Point where
  s : ℝ
  D : ℝ
  G : ℝ
  r : ℝ
  h : ℝ
  k : ℝ
  j : ℝ
  l : ℝ

namespace Point
variable (P : Point)
def val (d X Y : ℝ) :=
  profileNorm P.s d X Y P.D P.G P.r P.h P.k P.j P.l

structure Valid (v d X y : ℝ) : Prop where
  coord : 2*π*P.s = y
  range : P.s ∈ half
  gap : P.D ∈ Icc (1/6+y^2/360) (1/6+y^2/360+0.000094*y^4)
  size : ∃ a ∈ Icc (-0.000018:ℝ) 0.000016, P.r = exp (-(y^2*X*logPoly v a (y^2)))
  radial : 1-P.r = y^2*P.G
  skew : ∃ b ∈ Icc (-0.00006:ℝ) 0.00035, P.k = d*X*argPoly v b (y^2)
  phase : P.h = d*X/6+y^2*P.k
  taylor : Trig (y^2*P.h^2) P.j P.l

end Point

lemma normalized_sq (hn : 19 ≤ n) (hv : 0 < v) (hw : w = width n v) (u : ℝ) :
    n*v*(w*u)^2 = u^2 := by
  have hn' : 0 < n := by omega
  rw [hw,width,mul_pow,div_pow,sq_sqrt (by positivity)]
  field_simp

theorem point (hn : 19 ≤ n) (he : v = p*(1-p)) (hv : v ∈ Icc (0.13:ℝ) (1/4))
    (hw : w = width n v) (hu : 0 < u) (hy : w*u ≤ 2) :
    ∃ P : Point, P.Valid v (1-2*p) (u^2) (w*u) ∧
      envelope n p v w u = exp (-u^2/2)*P.val (1-2*p) (u^2) ((w*u)^2)/(2*π) := by
  let y := w*u
  let s := stepSize w*u
  have hv' : 0 < v := by linarith [hv.1]
  have hw' : 0 < w := hw.symm ▸ width_pos hn hv'
  have hy' : 0 < y := mul_pos hw' hu
  have ha : 2*π*s = y := by unfold y s stepSize;field_simp
  have hs : s ∈ half := by
    refine ⟨by unfold s stepSize;positivity,?_⟩
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ 2*π by positivity)
    rw [ha]
    unfold y
    linarith only [hy,pi_gt_three]
  obtain ⟨a,ha',b,hb',hm,hk⟩ := kernel_polar he hv ⟨hy',hy⟩ ha (normalized_sq hn hv' hw u)
  let r := exp (-(y^2*u^2*logPoly v a (y^2)))
  let k := (1-2*p)*u^2*argPoly v b (y^2)
  let h := (1-2*p)*u^2*(1/6+y^2*argPoly v b (y^2))
  let G := (1-r)/y^2
  have hr : 1-r = y^2*G := (mul_div_cancel₀ _ (pow_pos hy' 2).ne').symm
  have hh : h = (1-2*p)*u^2/6+y^2*k := by unfold h k;ring
  obtain ⟨j,l,ht,hc,hf⟩ := trig (y*h)
  rw [mul_pow] at ht hc hf
  let P : Point := ⟨s,gapCoef s,G,r,h,k,j,l⟩
  refine ⟨P,⟨ha,hs,gap_bounds hs ha,⟨a,ha',rfl⟩,hr,⟨b,hb',rfl⟩,hh,ht⟩,?_⟩
  exact local_formula hy' hy rfl ha hs hr hh hc hf hm hk

end Zolotarev.Projection
