module

public import Proof.Zolotarev.FixedRow

@[expose] public section

/-!
The five rational choices of rates for the cut at -1/4. The rows use
three ranges of the group probability in the upper case and two in the lower.
-/

noncomputable section
namespace Zolotarev.Cut.LocalRow.AtFive

open Set MeasureTheory

def m : ℝ := 1.09

def upperRow (s : Rates) (u : ℝ) : LocalRow :=
  ⟨s,u,0.095,0.1315,0.4,0.132,0.317,0.753,0.691,true,a⟩

def lowerRow (s : Rates) (u : ℝ) : LocalRow :=
  ⟨s,u,0.040,0.1276,0.4,0.053,0.053,0.551,0.462,false,a⟩

def upperA := upperRow ⟨0.852,0.791,0.257,0.049,0.283,0.005,0.012,0.417,0.828⟩ 0.467
def upperB := upperRow ⟨0.852,0.774,0.262,0.037,0.270,0.005,0.012,0.467,0.757⟩ 0.49
def upperC := upperRow ⟨0.852,0.770,0.263,0.032,0.265,0.005,0.012,0.49,0.725⟩ 0.50
def lowerA := lowerRow ⟨0.931,0.779,0.230,0.015,0.248,0.002,0.002,0.417,0.681⟩ 0.46
def lowerB := lowerRow ⟨0.931,0.763,0.235,0.007,0.241,0.002,0.002,0.46,0.631⟩ 0.50

set_option maxHeartbeats 1200000

local macro "row_check" : tactic => `(tactic|
  (constructor
   · constructor
     · constructor <;> norm_num [upperA, upperB, upperC, lowerA, lowerB, upperRow, lowerRow, mem_Icc]
     all_goals norm_num [upperA, upperB, upperC, lowerA, lowerB, upperRow, lowerRow, mem_Icc]
   all_goals norm_num [upperA,upperB,upperC,lowerA,lowerB,upperRow,lowerRow,mem_Icc,mem_Ioo,
     a,m,fee,cap,Rates.q₀,Rates.q₁,Rates.qm,Rates.qp,stairPrice,clipped,min_def]))

theorem upperA_safe : upperA.Safe 5 m := by row_check
theorem upperB_safe : upperB.Safe 5 m := by row_check
theorem upperC_safe : upperC.Safe 5 m := by row_check
theorem lowerA_safe : lowerA.Safe 5 m := by row_check
theorem lowerB_safe : lowerB.Safe 5 m := by row_check

end Zolotarev.Cut.LocalRow.AtFive
