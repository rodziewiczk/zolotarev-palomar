module

public import Proof.SevenPriceGrid
public import Mathlib.Data.Nat.Factorial.Basic

@[expose] public section

/-!
Exact integer values of the integrated wave on a dyadic subdivision
of the hundredths. The alternating sums are accumulated in two parts.
-/

namespace Zolotarev.Seven.Direct.Grid
open Tariff

def unit : ℕ := 6553600
def output : ℕ := 1000000000
def whole : ℕ := 13462012475717524605876073858941615558355851148193967190051391468057460367090535696797920946629681836680869097041958983702264048370902871114013579941370766400374327741701139895604871545254810788060989321379840000000000000000000000000000000000
def momScale : ℕ := 4*whole*10^12
def cmN (j : ℕ) := (j+3)*(whole/((j+1)*(j+2)))
def adjustN (j : ℕ) :=
  523598775596*cmN (j+1) +
  86128546333*cmN (j+3) +
  20239397141*cmN (j+5) +
  4993871077*cmN (j+7) +
  1244634645*cmN (j+9) +
  310925994*cmN (j+11) +
  77717134*cmN (j+13) +
  19428390*cmN (j+15) +
  4857041*cmN (j+17) +
  1214256*cmN (j+19) +
  303563*cmN (j+21) +
  75890*cmN (j+23)
def smN (j : ℕ) := 2*636619772370*(whole/(j+1))-adjustN (j+1)

def den : ℕ := 10000000000*unit
def powerN (j m : ℕ) := (whole/j.factorial)*den^(112-j)*(31415926536*m)^j
def scale : ℕ := momScale*whole*den^112

def cTerm (m k : ℕ) := powerN (2*k) m*(cmN (2*k)*10^12)
def sTerm (m k : ℕ) := powerN (2*k+1) m*smN (2*k)

def side (f : ℕ → ℕ) (n i : ℕ) := addTiles (fun k => if k%2=i then f k else 0) n
def upWave (m : ℕ) (neg : Bool) :=
  let u := side (cTerm m) 56 0 + side (sTerm m) 56 (if neg then 1 else 0)
  let d := side (cTerm m) 56 1 + side (sTerm m) 56 (if neg then 0 else 1)
  (1500001000*scale + output*u - output*d) / scale + 1

def waveN (i j : ℕ) : ℕ :=
  let k := (j+3)*unit
  if k ≤ i then upWave (i-k) false else upWave (k-i) true

end Zolotarev.Seven.Direct.Grid
