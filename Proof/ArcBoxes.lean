module

public import Proof.ArcSurface

@[expose] public section

/-! Integer tests used on the four corners of each box. The two
fourfold surfaces use the same normal term and the same denominator. -/

namespace Zolotarev.Arc
open Seven.Direct Seven.Direct.Grid Seven.Tariff

def mix (m : Model) (full : Bool) (p i : ℕ) :=
  addTiles (fun k => massN m p k*waveN full i k) (m.n+1)

def highN (m : Model) (full : Bool) (p i : ℕ) :=
  mix m full p i + m.quad*p*(unit-p)*unit^(m.n-2)

def errorN (m : Model) (l r i j : ℕ) :=
  (144*(r-l)^2+6*(j-i)^2)*unit^(m.n-2)*250000000

def main (b : Bool) := if b then right else left
def other (b : Bool) := if b then rightF else leftF

structure Test where
  a : ℕ
  b : ℕ
  c : ℕ
  ha : 0 < a
  hb : 0 < b

def rule (a b r c : ℕ) (ha : 0 < a) (hb : 0 < b) (hr : 0 < r) : Test :=
  ⟨(a*r)^2,1000000*(2*b)^2,c*(2*b)^2,by positivity,by positivity⟩

def outer := rule 85 111 100 0 (by decide) (by decide) (by decide)
def inner := rule 104 103 80 4576 (by decide) (by decide) (by decide)
def narrow := rule 126 101 100 0 (by decide) (by decide) (by decide)
def last := rule 126 101 85 756 (by decide) (by decide) (by decide)

def pass (q : Test) (b : Bool) (e p i : ℕ) : Bool :=
  let D := baseN model4
  let X := 8*(highN (main b) false p i+e)*q.b
  let Y := 8*bottomN (main b) p i*q.b+(q.c+q.a)*D
  let Z := 8*(highN (other b) true p i+e)*q.b
  let W := 8*bottomN (other b) p i*q.b+q.c*D
  decide (4*q.a*D*Z+(X-Y)^2 < 4*q.a*D*W)

def below (c e p i : ℕ) : Bool :=
  decide (1000000*(highN three false p i+e) < 1000000*bottomN three p i+c*baseN three)

def corners (f : ℕ → ℕ → Bool) (l r i j : ℕ) : Bool :=
  f l i && f l j && f r i && f r j

def window (n a b h l r i : ℕ) : Bool :=
  decide (a*unit ≤ 1000*l ∧ 1000*r ≤ b*unit ∧
    1000*(3*unit+n*r) ≤ 1000*i+h*unit)

def box3 (l r i j : ℕ) : Bool :=
  let c := if window 3 410 450 400 l r i then 432 else 0
  corners (below c (errorN three l r i j)) l r i j

def box4 (l r i j : ℕ) : Bool :=
  let e := errorN model4 l r i j
  let b := decide (3*unit < 4*(l+r))
  let check := fun q => corners (pass q b e) l r i j
  check outer ||
    (decide (350*unit ≤ 1000*l ∧ 1000*r ≤ 390*unit) &&
      check inner && (check narrow || (window 4 355 365 450 l r i && check last)))

def cover (box : ℕ → ℕ → ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0,l,r,i,j => box l r i j
  | n+1,l,r,i,j =>
    box l r i j ||
    (if 144*(r-l)^2 ≥ 6*(j-i)^2 then
      cover box n l ((l+r)/2) i j && cover box n ((l+r)/2) r i j
    else
      cover box n l r i ((i+j)/2) && cover box n l r ((i+j)/2) j)

end Zolotarev.Arc
