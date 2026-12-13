module

public import Proof.BoxSeed

@[expose] public section

/-! Simultaneous doubling, also valid at the removable singularity. -/
namespace Zolotarev.Projection
open Real Seven.FP

def PairBox.next (P : PairBox) : PairBox :=
  ⟨P.e.square,.pos (dn P.d.pl (M+P.e.pl)/2) (up P.d.ph (M+P.e.ph)/2+1)⟩

def PairBox.raise (P : PairBox) : ℕ → PairBox
  | 0 => P
  | n+1 => (P.raise n).next

def Box.wave (I : Box) := ((I.divN 1024).seed).raise 10

variable {x y : ℝ} {a b k : ℕ} {I J : Box}
lemma ExpEnc.next {P : PairBox} (h : ExpEnc x P) : ExpEnc (2*x) P.next := by
  have he : exp (-(2*x)) = exp (-x)^2 := by rw [show -(2*x) = -x+-x by ring,exp_add,sq]
  refine ⟨he.symm ▸ h.rad.square,?_⟩
  obtain ⟨t,ht,hd,hh⟩ := h.diff
  have hp := (exp_pos (-x)).le
  have l := ((hd.low ht).mul (one_dn.add (h.rad.low hp))).divNat (show 0 < 2 by decide)
  have u := ((hd.high ht).mul (one_up.add (h.rad.high hp))).divNat (show 0 < 2 by decide)
  norm_num only [Nat.cast_ofNat] at l u
  refine ⟨_,u.1,encPos l u,?_⟩
  rw [he]
  linarith only [hh,congrArg (fun z => z*exp (-x)) hh]

lemma ExpEnc.raise {P : PairBox} (h : ExpEnc x P) (k : ℕ) :
    ExpEnc (2^k*x) (P.raise k) := by
  induction k with
  | zero => simpa [PairBox.raise] using h
  | succ k ih =>
    rw [pow_succ',mul_assoc]
    exact ih.next

theorem Enc.wave (hx : Enc x I) (h : -512 ≤ x) : ExpEnc x I.wave := by
  have h₀ := hx.divN (show 0 < 1024 by decide)
  norm_num only [Nat.cast_ofNat] at h₀
  have hf := (h₀.seed (by linarith)).raise 10
  rw [show (2:ℝ)^10 * (x/1024) = x by ring] at hf
  exact hf

lemma Enc.radial {g r G Y : ℝ} (hg : Enc g I) (hY : Enc Y J)
    (hy : 0 < Y) (hx : -512 ≤ Y*g) (he : r = exp (-(Y*g))) (hd : 1-r = Y*G) :
    Enc r (I.scale J).wave.e ∧ Enc G (I.scale (I.scale J).wave.d) := by
  have hw := (hg.scale hY hy.le).wave (by rwa [mul_comm])
  rw [mul_comm g Y] at hw
  rw [he] at hd ⊢
  obtain ⟨t,ht,hb,hc⟩ := hw.diff
  have hq : G = g*t := by
    apply mul_left_cancel₀ hy.ne'
    rw [← hd,hc,mul_assoc]
  rw [hq]
  exact ⟨hw.rad,hg.scale hb ht⟩

end Zolotarev.Projection
