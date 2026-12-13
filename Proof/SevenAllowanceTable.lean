module

public import Proof.SevenPriceGrid

@[expose] public section

/-!
Directed upper sums for the reflected part of the Fourier reference.
The argument of the bound is the Bernoulli variance.
-/

namespace Zolotarev.Seven.Direct
open FP Tariff Comparison
variable (d : ℕ)

def panel (v N k : ℕ) :=
  let i := k*M/(2*N)
  let j := (k+1)*M/(2*N)+1
  let a := aL i j (decide (25*(k+1) ≤ 18*N))
  up (bU j) (pwr (root (M - dn v a)) (sampleSize d))

def areaAt (v N : ℕ) := addTiles (panel d v N) N / (2*N) + 1

def area := areaAt 4

end Zolotarev.Seven.Direct
