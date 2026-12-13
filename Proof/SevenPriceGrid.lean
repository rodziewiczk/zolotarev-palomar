module

public import Proof.SevenArithmetic
public import Proof.SevenBands

@[expose] public section

/-!
Directed arithmetic for scalar price inequalities at sample sizes of at least three. The
discretization uses the half interval and includes 9/25 as a grid node.
-/

namespace Zolotarev.Seven.Tariff

open FP

def piL := 31415920000
def piU := 31415930000

def powL (a : ℕ) : ℕ → ℕ
  | 0 => M
  | n+1 => dn (powL a n) a

def xL (i : ℕ) := dn piL i
def xU (j : ℕ) := up piU j
def dlL (i : ℕ) := let x := xL i; x/3 + powL x 3/45
def duU (j : ℕ) :=
  let y := xU j
  y/3+1 + (pwr y 3/45+1) + up 30000000 (pwr y 5)

def hyp (a b : ℕ) := root (up a a + up b b)
def kU (i j : ℕ) :=
  hyp (up j (M-i)) (3183110000 - dn (dn i (M-j)) (dlL i))
def slopeU (i j : ℕ) :=
  let d := duU j
  hyp (M-2*i) (up (up (xU j) (M-i)) (M + up d d) - dlL i)
def bU (j : ℕ) := let d := duU j; up j (root (M+up d d))

def sineL (i j : ℕ) :=
  let x := xL i
  let y := xU j
  x - (pwr y 3/6+1) + powL x 5/120 - (pwr y 7/5040+1)
def sineU (i j : ℕ) := xU j - powL (xL i) 3/6 + (pwr (xU j) 5/120+1)
def distL (i j : ℕ) := let f := sineL i j; 4 * dn f f
def distU (i j : ℕ) := let f := sineU i j; 4 * up f f

def aL (i j : ℕ) (line : Bool) :=
  if line then distL i j else
    let x := 2*xL (M-j)
    let y := 2*xU (M-i)
    dn (dn x x) (M - (y/5+1))

def aU (i j : ℕ) (line : Bool) :=
  if line then distU i j else
    let x := 2*xL (M-j)
    let y := 2*xU (M-i)
    up (up y y) (M - x/5)

def oneMinus (r a : ℕ) := M - dn a (dn (recip r) (recip r))
def pU (r i j : ℕ) := oneMinus r (distL i j)

def radialU (l r i j : ℕ) (tight : Bool) :=
  if tight then pU r i j + (up 600000000 (pwr (up (2*xU j) (inv l)) 3)/3+1)
  else
    let w := dn (2*xL i) (recip r)
    M - dn (dn w w) (M - (up 10230000000 (2*xU j)/5+1))

open Comparison
variable (d : ℕ)

/-- For an even exponent use integer powers of the squared modulus. -/
def halfPower (a : ℕ) :=
  if d%2 = 0 then pwr a (d/2+1) else pwr (root a) (d+2)

def vU (l r i j : ℕ) (tight : Bool) :=
  let c := pwr (up (2*piU) (inv l)) 3
  up (up (up (up ((sampleSize d)*M/12+1) (kU i j)) c) (up j j))
    (halfPower d (radialU l r i j tight) + halfPower d (pU r i j))

def gU (l r i j : ℕ) (line : Bool) :=
  let a := up (sampleSize d*aU i j line) (pwr (inv l) 3)
  let t := root (oneMinus r (aL i j line))
  up (up (bU j) a) (pwr t (d+1)) +
    up (up (slopeU i j) (pwr (root (pU r i j)) (sampleSize d))) (inv l)

def edge (l r : ℕ) :=
  up (up 2965000000 (pwr (root (oneMinus r (4*M))) (sampleSize d))) (inv l)

def tile (l r N : ℕ) (mode : Option Bool) (k : ℕ) :=
  let i := k*M/(2*N)
  let j := (k+1)*M/(2*N)+1
  match mode with
  | none => gU d l r i j (decide (25*(k+1) ≤ 18*N))
  | some t => vU d l r i j t

def addTiles (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => addTiles f k + f k

def bound (l r N : ℕ) (mode : Option Bool) :=
  let t := addTiles (tile d l r N mode) N / (2*N) + 1
  up (root ((sampleSize d)*M)) (t + match mode with | none => edge d l r | some _ => 0)

def checkedAt (l r N g v w : ℕ) : Bool :=
  decide (0 < N ∧ N % 25 = 0 ∧ 0 < l ∧
    bound d l r N none ≤ g ∧ bound d l r N (some false) ≤ v ∧
    (21560000000 ≤ l ∨ bound d l r N (some true) ≤ w))

def checked := checkedAt 4

end Zolotarev.Seven.Tariff
