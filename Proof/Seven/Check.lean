module


@[expose] public section

/- The executable part of the univariate Bernstein certificate. All tests are over integers. -/
namespace Zolotarev.Seven

/-- Least significant block first, 4096 bits per block. -/
def chunks : List Nat → Nat
 | [] => 0
 | v :: vs => v + ((chunks vs) <<< 4096)

structure Cell where
  left : Nat
  right : Nat
  mode : Nat
  radius : Nat
  charge : Nat
  data : Nat → Nat

def digit (a i : Nat) : Int :=
  Int.ofNat ((a >>> (64*i)) % 18446744073709551616) - 9223372036854775808

def Cell.get (c : Cell) (j i : Nat) := digit (c.data j) i
def Cell.k (c : Cell) (i : Nat) := - c.get 1 i - (c.charge : Int)

def neg (k x y : Int) : Bool := decide (4*k*x + y*y < 0)

def ray (k x y s z : Int) : Bool :=
  neg k x y || (decide (s*(3000*y - 2*k*z) ≤ 0) &&
    decide (9000000*x + 3000*y*z - k*z*z < 0))

def inside (k x y : Int) (m : Nat) (a : Nat → Int) : Bool :=
  ray k x y (-1) (-1000) && ray k x y 1 710 &&
  neg k (x+a 4) (y+a 5) && neg k (x+a 6) (y+a 7) &&
  neg k (x+a 8) (y+a 9) && (m == 2 || neg k (x+a 10) (y+a 11)) &&
  ray k (x+a 10) (y+a 11) 1 650 && neg k (x+a 12) (y+a 13)

def entry (c : Cell) (i : Nat) : Bool :=
  let k := c.k i
  let x := c.get 2 i
  let y := c.get 3 i
  decide (0 < k) && decide (c.get 0 i * 10000000000000000 ≤ (c.radius:Int)*c.radius) &&
    if c.mode == 0 then neg k x y else inside k x y c.mode (fun j => c.get j i)

def every (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | n+1 => f n && every f n

def valid (c : Cell) : Bool :=
  decide (c.left < c.right) &&
  decide (1852025917745220*c.radius ≤ 100000000000000*c.charge) &&
  (c.mode == 0 || (decide (5440 < c.left) && decide (c.right < 7536) &&
    (c.mode == 1 || (c.mode == 2 && decide (6720 < c.left))))) &&
  every (entry c) 417

end Zolotarev.Seven
