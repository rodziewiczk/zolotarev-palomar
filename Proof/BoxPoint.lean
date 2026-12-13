module

public import Proof.BoxPoly
public import Proof.BoxTrig

@[expose] public section

/-! All eight coordinates of the regularized Fourier vector on a panel. -/
namespace Zolotarev.Projection
open Real Seven.FP Set
variable {v y z X d Y : ℝ} {I J A B : Box} {P : Point}

structure Frame where
  s : Box
  D : Box
  G : Box
  r : Box
  h : Box
  k : Box
  j : Box
  l : Box

structure Frame.Holds (F : Frame) (P : Point) : Prop where
  s : Enc P.s F.s
  D : Enc P.D F.D
  G : Enc P.G F.G
  r : Enc P.r F.r
  h : Enc P.h F.h
  k : Enc P.k F.k
  j : Enc P.j F.j
  l : Enc P.l F.l

def frame (I J A B : Box) : Frame :=
  let Z := B.square
  let g := (I.logP Z).scale A
  let wave := (g.scale Z).wave
  let k := (J.scale A).mul (I.argP Z)
  let h := ((J.scale A).divN 6).add (k.scale Z)
  let t := Z.times h.square
  ⟨B.coord,Z.gap,g.scale wave.d,wave.e,h,k,t.j,t.lc⟩

theorem frame_ok (hp : Point.Valid P v d X y) (hv : v ∈ Icc (0.13:ℝ) (1/4))
    (hx : X ∈ Icc (0:ℝ) 144) (hy : y ∈ Ioc (0:ℝ) 2)
    (hi : Enc (1-4*v) I) (hj : Enc d J) (ha : Enc X A) (hb : Enc y B) :
    (frame I J A B).Holds P := by
  have hp' : 0 ≤ 1-4*v := by linarith only [hv.2]
  have hz : y^2 ∈ Icc (0:ℝ) 4 := ⟨sq_nonneg _,by nlinarith only [hy.1,hy.2]⟩
  have he := hb.square
  obtain ⟨a,hs,hr⟩ := hp.size
  obtain ⟨b,ht,hk⟩ := hp.skew
  have hg := (hi.logP hp' he hz.1 hs).scale ha hx.1
  rw [show y^2*X*logPoly v a (y^2) = y^2*(logPoly v a (y^2)*X) by ring] at hr
  obtain ⟨hr',hg'⟩ := hg.radial he (pow_pos hy.1 2) (exp_start hv hz hx hs.1) hr hp.radial
  have hd := hj.scale ha hx.1
  have hk' := hd.mul (hi.argP hp' he hz.1 ht)
  rw [← hk] at hk'
  have hh := (hd.divN (show 0 < 6 by decide)).add (hk'.scale he hz.1)
  rw [Nat.cast_ofNat,mul_comm P.k,← hp.phase] at hh
  have hq := he.times hh.square hz.1 (sq_nonneg _)
  exact ⟨hb.coord hp hy.1.le,he.gap hp hz.2,hg',hr',hh,hk',hq.j hp.taylor,hq.lc hp.taylor⟩

end Zolotarev.Projection
