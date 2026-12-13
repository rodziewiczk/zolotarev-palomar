module

public import Proof.SevenArithmetic

@[expose] public section

/-!
Scalar quadrature rules. All inputs represent nonnegative reals
scaled by M except for the integration index and grid size.
-/

namespace Zolotarev.Seven.Grid
open FP

def invLo (r : ℕ) := recip (r+8000000000)
def invHi (l : ℕ) := inv (l+8000000000)
def spLo (r : ℕ) := 6*invLo r
def spHi (l : ℕ) := 6*invHi l

def cubicHi (v : ℕ) := up 10480000000 v + up 11800000000 (pwr v 3)
def normHi (v : ℕ) := let w := cubicHi v; root (M+up w w)
def poleHi (x y : ℕ) :=
  let v := up y (M-x)
  let w := 3184800000 - dn (dn 10460000000 (M-y)) (dn x x)
  root (up v v + up w w)

def profLo (x y : ℕ) :=
  let a := 6*x
  let b := 6*y
  dn (dn a a) (M-(b/5+1)-(up b (4*M-a)/280+1))

def arcLo (x y : ℕ) :=
  let w := (31400000000-3*y) - (pwr (31400000000-3*x) 3 /6+1)
  4*dn w w

def cap (r v : ℕ) :=
  let u := invLo r
  root (M-dn v (dn u u))

def sumHi (k f g : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => sumHi k f g n + up (pwr f n) (pwr g (k-1-n))

def first (k l r x y : ℕ) :=
  let c := spHi l
  let u := dn (spLo r) x
  let g := decay (dn u u / 2)
  let f := cap r (profLo x y)
  let e := up (up (pwr c 3) (up y y)) (r/6+1+(up c y/8+1))
  up (up (poleHi x y) e) (sumHi k f g k) + up (up (M-x) (normHi y)) (pwr g k)

def second (k r x y : ℕ) (line : Bool) :=
  let f := cap r (if line then profLo x y else arcLo x y)
  up (up (M-x) (normHi (M-x))) (pwr f k)

def argLo (k r : ℕ) :=
  let u := dn (spLo r) 3750000000
  k*dn u u / 2
def argHi (k l : ℕ) :=
  let u := up (spHi l) 3750000000
  k*up u u / 2 + 1

def last (k l r : ℕ) :=
  let a := argLo k r
  let v := recip (argHi k l + M)
  up 1592356688 (up (decay a) (inv a-dn v v))

def panel (k l r N i : ℕ) :=
  let x := i*M/N
  let y := (i+1)*M/N+1
  if 8*(i+1) ≤ 3*N then first k l r x y else second k r x y (decide (3*(i+1) ≤ 2*N))

def total (k l r N : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => total k l r N n + panel k l r N n

def checkAt (k w c l r N : ℕ) : Bool :=
  decide (0 < argLo k r ∧ 0 < N ∧ N % 24 = 0 ∧
    w * (total k l r N N + N * last k l r) ≤ c * N * l)

def check := checkAt 7 264600 40144

end Zolotarev.Seven.Grid
