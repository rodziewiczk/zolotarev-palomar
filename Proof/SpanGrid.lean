module

public import Proof.SpanReduction
public import Proof.LargeGrid

@[expose] public section

/-! Upper sums for the single parameter a = √n / (ρ + 4/5).
The other multiplier g = (ρ + 4/5) / ρ is determined from the
right endpoint r and the lower bound on n. -/
namespace Zolotarev.Span.Grid
open Seven.FP Seven.Grid

def firstHi (l r w x y : ℕ) :=
  let z := dn l x
  let t := up r y
  let c := 36*M+12*up y y
  let p := decay (18*(dn (dn l l) (profLo x y)/2)/19)
  let q := decay (18*(18*dn z z)/19)
  up (up (poleHi x y) (up c (up t t))) ((p+q)/2+1) +
    up w (up (up (M-x) (normHi y)) (decay (18*dn z z)))

def secondHi (l w x y : ℕ) (line : Bool) :=
  up w (Large.Grid.secondHi l x y line)

def sumHiAt (l r w N : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => sumHiAt l r w N i + panelRule (firstHi l r w) (secondHi l w) N i

def check (l r w N : ℕ) := decide (0 < dn l l ∧ 0 < N ∧ N % 24 = 0 ∧
  (14*M ≤ 10*w ∨ 435*M*M+80*r*w ≤ 435*M*w) ∧
  400*r*(sumHiAt l r w N N + N*up w (Large.Grid.tailHi l)) ≤ 163*N*M*M)

end Zolotarev.Span.Grid

noncomputable section
namespace Zolotarev.Span.Grid
open MeasureTheory Set Real Frequency Seven.Smoothing Seven.FP Seven.Grid

variable {l r w x y : ℕ} {a s : ℝ}

lemma first_up (hl : Dn a l) (hr : Up a r) (hx : Dn s x) (hy : Up s y) (hs : s ∈ Ioo 0 τ) :
    band a (val w) s ≤ val (firstHi l r w x y) := by
  have hh := hs.2.le.trans split_mem.2
  have hv := prof_ge hx hy (by linarith [hs.2,show τ=3/8 from rfl])
  have he := (((hl.square.mul hv).divNat (show 0 < 2 by decide)).mulNat 18).divNat
    (show 0 < 19 by decide)
  have he' := (((hl.mul hx).square.mulNat 18).mulNat 18).divNat (show 0 < 19 by decide)
  have hm := (he.decay.add he'.decay).divNat (show 0 < 2 by decide)
  norm_num only [Nat.cast_ofNat] at hm
  rw [← div_mul_eq_mul_div,← div_mul_eq_mul_div (18:ℝ) (19:ℝ) (18*(a*s)^2)] at hm
  have hc := (one_up.mulNat 36).add (hy.square.mulNat 12)
  norm_num only [Nat.cast_ofNat,mul_one] at hc
  have h₁ := ((pole_le hx hy hs).mul (hc.mul (hr.mul hy).square)).mul hm
  have h₂ := ((one_up.sub hx hh).mul (norm_le hy)).mul (((hl.mul hx).square.mulNat 18).decay)
  have hw : Up (val w) w := ⟨nn _,le_rfl⟩
  simpa only [band,coefficient,mean,upper,lower,Large.normal,firstHi,Nat.cast_ofNat] using
    (h₁.add (hw.mul h₂)).2

lemma second_up (hl : Dn a l) (hx : Dn s x) (hy : Up s y) (hs : s ∈ Ioo τ 1)
    (line : Bool) (hc : line = true ↔ 6*s ≤ 4) :
    val w * Large.high a s ≤ val (secondHi l w x y line) := by
  have hw : Up (val w) w := ⟨nn _,le_rfl⟩
  have he : 0 ≤ Large.high a s := by
    have hh : 0 ≤ 1-s := by linarith [hs.2]
    unfold Large.high kernelCap Large.kernel
    positivity
  exact (hw.mul ⟨he,Large.Grid.second_up hl hx hy hs line hc⟩).2

end Zolotarev.Span.Grid
