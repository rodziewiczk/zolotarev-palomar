module

public import Proof.TileCheck
public import Proof.ProjectCut

@[expose] public section

/-! Composition in either parameter, including a final unbounded range. -/
namespace Zolotarev.Projection
open Real Set Seven.FP Central Bridge BerryEsseen
variable {n m k a b i j : ℕ} {u p v w x y L : ℝ} {mode : Bool} {I J W V : Box} {R S : Roof}
variable {r l : ℕ}

theorem Region.join (h : Region m k i l) (g : Region m k l j) : Region m k i j := by
  intro n hn hk p hp hv
  rcases le_total p (val l) with hl|hl
  · exact h hn hk ⟨hp.1,hl⟩ hv
  · exact g hn hk ⟨hl,hp.2⟩ hv

theorem Region.extend (h : Region m l i j) (g : Region (l+1) k i j) : Region m k i j := by
  intro n hn hk p hp hv
  rcases le_or_gt n l with hl|hl
  · exact h hn (.inr hl) hp hv
  · exact g hl hk hp hv

theorem Region.bound (h : Region 19 0 1530000000 8470000000) (hn : 19 ≤ n) : Bound n := by
  intro p _ hv
  have hp : p ∈ Icc (val 1530000000) (val 8470000000) := by
    constructor <;> norm_num [val,M] <;> nlinarith only [hv]
  exact h hn (.inl rfl) hp hv

theorem Region.equality (h : Region 19 0 1530000000 8470000000) (hn : 19 ≤ n) :
    optimalConstant n = CQ n :=
  Zolotarev.Projection.equality hn (h.bound hn)

end Zolotarev.Projection
