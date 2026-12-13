module

public import Proof.Zolotarev.PadBench

@[expose] public section

/-!
The degree-seven rational approximation and two residuals. Every
coefficient used by the integer sign test is checked from these data
by ordinary kernel reduction.
-/

namespace PadBench

def fact : Nat → Nat
  | 0 => 1
  | n+1 => (n+1)*fact n

def mulC (a : Int) (xs : List Int) := xs.map (fun x => a*x)

def plus : List Int → List Int → List Int
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x+y) :: plus xs ys

def times : List Int → List Int → List Int
  | [], _ => []
  | x :: xs, ys => plus (mulC x ys) (0 :: times xs ys)

def num : List Int := [
  281201619871377777224458062833449174196143248000,
  36928565113693085450881710859899552433632264000,
  12441611088096512546886979825250325926227684800,
  636545239190437696833372276458403620112884400,
  87619514103490805012229314078378088271544400,
  1594148893206170066769620026939994086035960,
  105642082863616429089764789580552970958280,
  -170240822599279898943068281052739695233]

def den : List Int := [
  281201619871377777224458062833449174196143248000,
  130662438404152344525701065137715943832346680000,
  27875595235676182999674861921144056450728920000,
  3557443140938163701880078375293141725124600400,
  295025457786318581831509925053504974980581200,
  16009136420045653059036308794343585856987720,
  530608284264065019257235110639847946417800,
  8368138153363901541378059105853742166625]

def common : Int := 147222008567741524462379837041803264000000

def divisor (i : Nat) : Int := ((fact i * (2*i+1) : Nat) : Int)
def coeff (i : Nat) : Int := ((-1 : Int)^i * common) / divisor i

def series : List Int := (List.range 27).map coeff
def diff := plus (times den series) (mulC (-common) num)
def raw (sign : Int) := plus (mulC (sign*10^8) diff) (mulC (-3*common) den)

def pack (n : Nat) (c : List Int) : List Int :=
  (List.range (n+1)).map (fun j => (c[j]?).getD 0 * 5^j * (fact (n-j) : Int))

def exactAt (i : Nat) : Bool := coeff i * divisor i == (-1 : Int)^i * common

theorem exactTerms : ((List.range 27).all exactAt) = true := by
  decide +kernel

theorem degree : (raw 1).length = 34 ∧ (raw (-1)).length = 34 := by
  decide +kernel

set_option maxHeartbeats 1500000 in
theorem pack_eq :
    pack 33 (raw 1) = mulC 19305 above ∧
    pack 33 (raw (-1)) = mulC 19305 below := by
  decide +kernel




end PadBench
