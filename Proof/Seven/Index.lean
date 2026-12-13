module

public import Proof.Seven.Check
public import Proof.Seven.Cell0
public import Proof.Seven.Cell1
public import Proof.Seven.Cell2
public import Proof.Seven.Cell3
public import Proof.Seven.Cell4
public import Proof.Seven.Cell5
public import Proof.Seven.Cell6
public import Proof.Seven.Cell7
public import Proof.Seven.Cell8
public import Proof.Seven.Cell9
public import Proof.Seven.Cell10
public import Proof.Seven.Cell11
public import Proof.Seven.Cell12
public import Proof.Seven.Cell13

@[expose] public section

namespace Zolotarev.Seven

def boxes : List Cell := [cell0, cell1, cell2, cell3, cell4, cell5, cell6, cell7, cell8, cell9, cell10, cell11, cell12, cell13]

def chain (endpt : Nat) : Nat → List Cell → Bool
  | start, [] => start == endpt
  | start, c :: cs => (start == c.left) && chain endpt c.right cs

def layerCount (c : Cell) : Nat := if c.mode = 0 then 1 else if c.mode = 1 then 8 else 7
def checks (l : List Cell) : Nat := ((l.map layerCount).sum)*417

theorem on_grid : chain 13760 2240 boxes = true := by decide +kernel
theorem count_exact : checks boxes = 24603 := by decide +kernel

theorem box_valid : ∀ c ∈ boxes, valid c = true := by
  simp only [boxes, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨cert0, cert1, cert2, cert3, cert4, cert5, cert6, cert7, cert8, cert9, cert10, cert11, cert12, cert13⟩


end Zolotarev.Seven
