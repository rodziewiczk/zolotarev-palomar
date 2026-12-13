module

public import Proof.Seven.Input

@[expose] public section

namespace Zolotarev.Seven

set_option maxHeartbeats 0
set_option maxRecDepth 8192
def wide (a w i : Nat) : Int :=
  Int.ofNat ((a >>> (w*i)) % (2^w)) - Int.ofNat (2^(w-1))
def choose (i : Nat) := wide chooseData 448 i
def base : Nat := 2^6656
def hom (a : Nat → Int) (P Q : Nat) : Nat → Int
 | 0 => a 0
 | i+1 => hom a P Q i * (P:Int) + a (i+1) * ((Q^(i+1):Nat):Int)
/-- Homogeneous Horner evaluation by balanced subdivision. The last
argument is the degree. The offset is measured from the highest power. -/
def tree (a : Nat → Int) (P Q : Nat) : Nat → Nat → Nat → Int
  | 0, o, n => hom (fun i => a (o+i)) P Q n
  | _+1, o, 0 => a o
  | k+1, o, n+1 =>
      let m := n / 2
      let r := n - m
      tree a P Q k o m * ((P^(r+1):Nat):Int) +
        tree a P Q k (o+(m+1)) r * ((Q^(m+1):Nat):Int)

def evalInput (c : Cell) (j : Nat) : Int :=
  tree (fun i => wide (powerData j) 384 (416-i)) (c.left+c.right*base) (16000*(1+base)) 6 0 416
def evalT (c : Cell) (j : Nat) : Int :=
  tree (fun i => choose (416-i) * c.get j (416-i)) base 1 6 0 416 * (16000^416 : Nat)
def margin : Nat := 10000 * (16000*(1+base))^416
def mask : Nat := (base/2) * ((base^417-1)/(base-1))
def close (c : Cell) (j : Nat) : Bool :=
  let d := evalInput c j - evalT c j
  decide (0 ≤ (margin:Int)+d) && decide (0 ≤ (margin:Int)-d) &&
    ((((Int.toNat (margin+d)) ||| (Int.toNat (margin-d))) &&& mask) == 0)

def allClose (c : Cell) := every (close c) 14
end Zolotarev.Seven
