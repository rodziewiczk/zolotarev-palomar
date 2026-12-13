module

public import Proof.SevenDirectGrid

@[expose] public section

/-! Integer bounds for the normal CDF at the grid points. -/
namespace Zolotarev.Seven.Direct

/-- Parameters for binomial interpolation. The charge is
(offset - quad * p * (1 - p)) / output - 1. -/
structure Model where
  n : ℕ
  offset : ℕ
  quad : ℕ
  lo : 3 ≤ n
  hi : n ≤ 18
  cap : quad ≤ (if n ≤ 4 then 2 else 1)*Grid.output

def curvature (m : Model) : ℕ := max 134 (81+(5*(m.n*(m.n-1))+3)/4)

def atSeven : Model := ⟨7,1354008000,863000000,by decide,by decide,by decide⟩
def atFive : Model := ⟨5,1401262000,961000000,by decide,by decide,by decide⟩

namespace Grid

def common : ℕ := 2^14*Nat.factorial 14*Nat.factorial 29
def divG (k : ℕ) := 2^k*k.factorial*(2*k+1)
def termG (a b k : ℕ) := common/divG k*a^k*b^(14-k)
def fullG (b : ℕ) := common*b^14
def plusG (a b n : ℕ) := side (termG a b) (n+1) 0
def minusG (a b n : ℕ) := side (termG a b) (n+1) 1
def gSize (a b n c : ℕ) :=
  Nat.sqrt (a*(plusG a b n - minusG a b n)^2*output^2*10000000/(b*fullG b^2*c))

def gaussianN (a b : ℕ) (neg : Bool) :=
  if neg then 500000000 - (gSize a b 14 62831853+1)
  else if 4*b ≤ a then 970000000
  else 500000000 + gSize a b 13 62831854

variable (m : Model)

def vNat (p : ℕ) := m.n*p*(unit-p)
def centre (p : ℕ) := 3*unit+m.n*p

def floorN (p i : ℕ) :=
  let c := centre m p
  if c ≤ i then gaussianN ((i-c)^2) (vNat m p) false
  else gaussianN ((c-i)^2) (vNat m p) true

end Grid
end Zolotarev.Seven.Direct
