module

public import Proof.LargeAnalytic

@[expose] public section

/-! Integer upper sums for a strip of the parameter axis. The endpoints
of a strip describe an entire interval. All arithmetic is rounded out. -/
namespace Zolotarev.Large.Grid
open Seven.FP Seven.Grid

def kernelHi (l v : ℕ) := decay (dn (dn l l) v / 2)
def firstHi (l r x y : ℕ) :=
  let w := up r y
  let z := dn l x
  let e := up (poleHi x y) (37*up w w)
  up e (kernelHi l (profLo x y)) + up (up (M-x) (normHi y)) (decay (18*dn z z))

def secondHi (l x y : ℕ) (line : Bool) :=
  let v := if line then profLo x y else arcLo x y
  up (up (M-x) (normHi (M-x))) (kernelHi l v)

def tailHi (l : ℕ) :=
  let w := dn l l
  up (decay (5*w/2)) (inv (15*w))

def sumHiAt (l r N : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => sumHiAt l r N i + panelRule (firstHi l r) (secondHi l) N i

def check (l r N : ℕ) := decide (0 < dn l l ∧ 0 < N ∧ N % 24 = 0 ∧
  100*r*(sumHiAt l r N N + N*tailHi l) ≤ 39*N*M*M)

end Zolotarev.Large.Grid

noncomputable section
namespace Zolotarev.Large.Grid
open MeasureTheory Set Real Frequency Seven.Smoothing Seven.FP Seven.Grid

variable {l r x y : ℕ} {a s : ℝ}

lemma kernel_up {v : ℕ} (hl : Dn a l) (hv : Dn (largeProfile (6*s)) v) :
    Up (kernel a s) (kernelHi l v) := by
  simpa only [kernel,kernelHi,Nat.cast_ofNat] using
    ((hl.square.mul hv).divNat (show 0 < 2 by decide)).decay

lemma first_up (hl : Dn a l) (hr : Up a r) (hx : Dn s x) (hy : Up s y) (hs : s ∈ Ioo 0 τ) :
    low a s ≤ val (firstHi l r x y) := by
  have hh := hs.2.le.trans split_mem.2
  have he := kernel_up hl (prof_ge hx hy (by linarith [hs.2,show τ=3/8 from rfl]))
  have h₁ := ((pole_le hx hy hs).mul ((hr.mul hy).square.mulNat 37)).mul he
  have h₂ := ((one_up.sub hx hh).mul (norm_le hy)).mul (((hl.mul hx).square.mulNat 18).decay)
  simpa only [low,normal,firstHi,Nat.cast_ofNat] using (h₁.add h₂).2

lemma second_up (hl : Dn a l) (hx : Dn s x) (hy : Up s y) (hs : s ∈ Ioo τ 1)
    (line : Bool) (hc : line = true ↔ 6*s ≤ 4) :
    high a s ≤ val (secondHi l x y line) := by
  have hv := one_up.sub hx hs.2.le
  have hu : Dn (largeProfile (6*s)) (if line then profLo x y else arcLo x y) := by
    split
    next h => exact prof_ge hx hy (hc.mp h)
    next h => exact arc_ge hx hy (not_le.mp (mt hc.mpr h)) hs.2.le
  exact ((hv.mul (norm_le hv)).mul (kernel_up hl hu)).2

lemma tail_up (hl : Dn a l) (hp : 0 < dn l l) : tail a ≤ val (tailHi l) := by
  have hv := ((hl.square.mulNat 5).divNat (show 0 < 2 by decide)).decay
  have hi := (hl.square.mulNat 15).inv (show 0 < 15*dn l l by omega)
  have he := (hv.mul hi).2
  norm_num only [Nat.cast_ofNat] at he
  unfold tail tailHi
  rw [show 2.5*a^2 = 5*a^2/2 by ring]
  exact he

end Zolotarev.Large.Grid
