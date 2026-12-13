module

public import Proof.SevenPriceGrid

@[expose] public section

/-! Upper sums at the fixed scale 1/r. A row is indexed by the
variance r², the allowed moment excess, and the number of panels per
sixth of a period. The last third is integrated in reverse. -/

namespace Zolotarev.Short.Grid
open Seven.FP Seven.Tariff

def power (v i j : ℕ) := root (M-dn v (distL i j))
def unitCost (w : ℕ) := pwr (up (2*piU) (root w)) 3
def perUnit (w z : ℕ) := up (unitCost w) (up z z)/6+1
def cubicT (w z : ℕ) := up z (perUnit w z)

def lossL (w i j : ℕ) :=
  let f := sineL i j
  let a := 2*up (sineU i j) (root (M-dn f f))
  let b := distU i j + up (2*xU (M-i)) a
  up (up 14800000000 (pwr (root w) 3)) b

def lowFactor (three : Bool) (x t : ℕ) :=
  if three then 3*up x x + 3*t + up t t
  else 4*pwr x 3 + 6*up (up x x) t + 4*up x (up t t) + pwr t 3

def lowCell (three face : Bool) (v w d i j : ℕ) :=
  let x := if face then power v i j else power v (M-j) (M-i)
  let k := if face then kU i j else up j (bU (M-i))
  up (up k (perUnit w j)) (lowFactor three x (up d (cubicT w j)))

def highCell (three budget : Bool) (v w d i j : ℕ) :=
  let l := lossL w i j
  let x := power v i j
  let t := cubicT w (M-i)
  let h := 2*up x x + up d l
  if three then up (bU j) (up 15000000000 l)
  else if budget then up (up (bU j) (up t t)) h
  else up (up (bU j) l) h

def lowTile (three : Bool) (v w d N k : ℕ) :=
  lowCell three (decide (k<3*N)) v w d (k*M/(6*N)) ((k+1)*M/(6*N)+1)

def highTile (three budget : Bool) (v w d N k : ℕ) :=
  highCell three budget v w d (k*M/(6*N)) ((k+1)*M/(6*N)+1)

def total (three : Bool) (v w d N : ℕ) :=
  addTiles (lowTile three v w d N) (4*N) +
  addTiles (highTile three false v w d N) (2*N)

def extra (v w d N : ℕ) :=
  addTiles (highTile false true v w d N) (2*N)

def check3 (v w N : ℕ) :=
  decide (0 < N ∧ 1732051*total true v w 600000000 N ≤ 323150*6*N*M)

def check4 (v w d N a b : ℕ) :=
  decide (0 < N ∧ 200000*total false v w d N ≤ (39508-a)*6*N*M ∧
    2000000*extra v w d N ≤ b*b*6*N*M)

end Zolotarev.Short.Grid
