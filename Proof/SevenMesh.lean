module

public import Proof.SevenNormalGrid
public import Proof.WaveBound
public import Mathlib.Data.Nat.Choose.Basic

@[expose] public section

/-!
Each leaf has one of two conclusions. Either the reference is strictly
negative, or it is in the phase window and below the three affine tests.
The choice of subdivision has no mathematical significance.
-/

namespace Zolotarev.Seven.Direct.Grid
open Tariff

variable (m : Model)

def massN (p k : ℕ) := p^k*(unit-p)^(m.n-k)*Nat.choose m.n k
def mixN (p i : ℕ) := addTiles (fun k => massN m p k*upperWave i k) (m.n+1)
def baseN := unit^m.n*output
def topN (p i : ℕ) := mixN m p i + m.quad*p*(unit-p)*unit^(m.n-2)
def bottomN (p i : ℕ) := (m.offset+floorN m p i)*unit^m.n
def errN (l r i j : ℕ) := (curvature m*(r-l)^2+2*(j-i)^2)*unit^(m.n-2)*250000000
def chargeN := 1000*baseN m
def negative (p i e : ℕ) : Bool := decide (topN m p i + e < bottomN m p i)

/-- The three affine tests use millionths, the two windows use thousandths.
The threshold index represents t + 3. -/
structure Tests where
  model : Model
  factor : ℕ
  height : ℕ
  leftSlope : ℕ
  leftCost : ℕ
  rightSlope : Bool → ℕ
  rightCost : Bool → ℕ
  pMax : ℕ
  uMax : ℕ
  pTight : ℕ
  uTight : ℕ
  useP : Bool

def sevenTests : Tests := ⟨atSeven,18521,33020,100625,503876,
  fun _ => 100625,fun b => if b then 609172 else 602999,471,570,420,550,false⟩

def fiveTests : Tests := ⟨atFive,11181,21200,127710,512250,
  fun b => if b then 77220 else 127710,fun b => if b then 391480 else 637140,462,520,427,360,false⟩

def atSix : Model := ⟨6,1383655000,938000000,by decide,by decide,by decide⟩

def sixTests : Tests := ⟨atSix,14697,10512,595680,225168,
  fun _ => 595680,fun _ => 269247,451,460,0,460,true⟩

variable (q : Tests)

def mulN := q.factor*1000000*unit

def pass (p i e : ℕ) (b : Bool) : Bool :=
  let u := (topN q.model p i + e)*mulN q
  let d := bottomN q.model p i*mulN q
  let c := chargeN q.model
  decide (u < d + q.height*unit*c ∧
    u+q.leftCost*unit*c < d+q.leftSlope*(if q.useP then p else i)*c ∧
    u+q.rightSlope b*(if q.useP then p else i)*c < d+q.rightCost b*unit*c)

def window (l r i j : ℕ) : Bool :=
  decide ((if q.model.n ≤ 4 then 310 else 340)*unit < 1000*l ∧ 1000*r < q.pMax*unit ∧ j < centre q.model l ∧
    1000*centre q.model r < 1000*i+q.uMax*unit)

def inner (l r i : ℕ) : Bool :=
  decide (q.pTight*unit < 1000*l ∧ 1000*centre q.model r < 1000*i+q.uTight*unit)

def away (l r i j : ℕ) : Bool :=
  decide (7 < q.model.n ∧ (j+7*unit < centre q.model l ∨ centre q.model r+5*unit < i))

def box (l r i j : ℕ) : Bool :=
  let e := errN q.model l r i j
  let b := inner q l r i
  away q l r i j || ((negative q.model l i e && negative q.model l j e &&
   negative q.model r i e && negative q.model r j e) ||
  (window q l r i j && pass q l i e b && pass q l j e b && pass q r i e b && pass q r j e b))

def treeFor : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, l, r, i, j => box q l r i j
  | n+1, l, r, i, j =>
    box q l r i j ||
    (if curvature q.model*(r-l)^2 ≥ 2*(j-i)^2 then
      treeFor n l ((l+r)/2) i j && treeFor n ((l+r)/2) r i j
    else
      treeFor n l r i ((i+j)/2) && treeFor n l r ((i+j)/2) j)

def tree := treeFor sevenTests

end Zolotarev.Seven.Direct.Grid
