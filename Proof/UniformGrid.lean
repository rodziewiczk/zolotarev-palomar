module

public import Proof.UniformBounds

@[expose] public section

namespace Zolotarev.Uniform.Grid
open Seven.FP Seven.Tariff

def damp (l k t : ℕ) := decay (k*(dn (dn l l) (t+dn t t/18)/2)/19)
def rayL (i j : ℕ) :=
  let x := 2*xL i
  dn (dn x x) (M-(up 10230000000 (2*xU j)/5+1))

def costV (l r i j : ℕ) :=
  let p := up (pwr r 3/12+1) (pwr (2*piU) 3)
  up (up (up p (kU i j)) (up j j)) (damp l 18 (rayL i j) + damp l 18 (distL i j))

def costG (l r i j : ℕ) (line : Bool) :=
  up (up (up (pwr r 3) (bU j)) (aU i j line)) (damp l 17 (aL i j line)) +
    up (up r (slopeU i j)) (damp l 19 (distL i j))
def endG (l r : ℕ) := up (up r 2965000000) (damp l 19 (4*M))

def panel (l r N : ℕ) (isV : Bool) (k : ℕ) :=
  let i := k*M/(2*N)
  let j := (k+1)*M/(2*N)+1
  if isV then costV l r i j else costG l r i j (decide (25*(k+1) ≤ 18*N))

def total (l r N : ℕ) (isV : Bool) := addTiles (panel l r N isV) N / (2*N)+1
def check (l r N v g : ℕ) := decide (0 < N ∧ N%25 = 0 ∧ total l r N true ≤ v ∧
  total l r N false + endG l r ≤ g)

end Zolotarev.Uniform.Grid

noncomputable section
namespace Zolotarev.Uniform.Grid
open MeasureTheory Set Real BerryEsseen Seven.Comparison Seven.Tariff Seven.FP
variable {s a : ℝ} {i j l r N v g : ℕ}

lemma damp_bound {k b : ℕ} {t : ℝ} (hl : Dn a l) (ht : Dn t b) :
    Up (damping a (k/19) t) (damp l k b) := by
  have hh := ht.add (ht.square.divNat (show 0 < 18 by decide))
  have he := ((((hl.square.mul hh).divNat (show 0 < 2 by decide)).mulNat k).divNat
    (show 0 < 19 by decide)).decay
  norm_num only [Nat.cast_ofNat] at he
  rw [← div_mul_eq_mul_div (k:ℝ) (19:ℝ)] at he
  exact he

lemma ray_bound (hs : s ∈ half) (hi : Dn s i) (hj : Up s j) : Dn (ray s) (rayL i j) := by
  have hu : Up (2*π*s) (2*xU j) := by rw [mul_assoc];exact (xu hj).mulNat 2
  have hx : Dn (2*π*s) (2*xL i) := by rw [mul_assoc];exact (xl hi).mulNat 2
  have hh := factor_nonneg hu.1 (by nlinarith only [hs.2,pi_pos]) (show (2:ℝ) ≤ 2 by norm_num)
  have hc : Up 1.023 10230000000 := by norm_num [Up,val,M]
  have he := (hc.mul hu).divNat (show 0<5 by decide)
  rw [Nat.cast_ofNat] at he
  exact hx.square.mul (one_dn.sub he hh.1)

lemma v_bound (hs : s ∈ half) (hi : Dn s i) (hj : Up s j) (hl : Dn a l) (hr : Up a r) :
    freq a s ≤ val (costV l r i j) := by
  have hh := (hr.pow 3).divNat (show 0<12 by decide)
  have hp := (pi_hi.mulNat 2).pow 3
  have h₁ := damp_bound (k := 18) hl (ray_bound hs hi hj)
  have h₂ := damp_bound (k := 18) hl (dist_bounds hs hi hj).1
  simpa only [freq,cosine,costV,Nat.cast_ofNat] using
    (((((hh.mul hp).mul (ku hs hi hj)).mul hj.square).mul (h₁.add h₂))).2

lemma g_bound (hs : s ∈ half) (hi : Dn s i) (hj : Up s j) (hl : Dn a l) (hr : Up a r)
    {line : Bool} (hc : line = true ↔ s ≤ 0.36) :
    move a s ≤ val (costG l r i j line) := by
  obtain ⟨ha,hb⟩ := a_bounds hs hi hj hc
  have h₁ := (((hr.pow 3).mul (bu hs hj)).mul hb).mul (damp_bound (k := 17) hl ha)
  have h₂ := (hr.mul (slopeHi hs hi hj)).mul (damp_bound (k := 19) hl (dist_bounds hs hi hj).1)
  simpa only [move,cosine,costG,Nat.cast_ofNat,div_self (by norm_num : (19:ℝ) ≠ 0)] using
    (h₁.add h₂).2

lemma end_bound (hl : Dn a l) (hr : Up a r) : boundary a ≤ val (endG l r) := by
  have ha : Dn 4 (4*M) := by norm_num [Dn,val,M]
  have hb : Up 0.2965 2965000000 := by norm_num [Up,val,M]
  simpa only [boundary,endG,Nat.cast_ofNat,div_self (by norm_num : (19:ℝ) ≠ 0)] using
    ((hr.mul hb).mul (damp_bound (k := 19) hl ha)).2

end Zolotarev.Uniform.Grid
