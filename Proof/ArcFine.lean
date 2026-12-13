module

public import Proof.ArcBoxes

@[expose] public section

/-! A second application on the smaller windows. At four observations
the improved bound on the excess improves both costs in the phase test. -/

namespace Zolotarev.Arc
open Seven.Direct Seven.Direct.Grid

def limit3 (l r i : ℕ) :=
  if window 3 414 444 375 l r i then
    (if 1000*r ≤ 437*unit then 346 else 250)
  else 0

def refine3 (l r i j : ℕ) :=
  corners (below (limit3 l r i) (errorN three l r i j)) l r i j

def fine := rule 143 97 100 0 (by decide) (by decide) (by decide)
def finer : Test := ⟨1000*(143*83)^2,1000000000*194^2,126412*194^2,by decide,by decide⟩

def refine4 (l r i j : ℕ) : Bool :=
  let check := fun q => corners (pass q false (errorN model4 l r i j)) l r i j
  check fine || (window 4 356 362 443 l r i && decide (713*unit ≤ 2000*l) && check finer)

end Zolotarev.Arc
