module

public import Proof.Zolotarev.FixedRow

@[expose] public section

/-!
The four rational choices of rates for the cut at -1/4. The rows use
two ranges of the group probability for each variance ordering.
-/

noncomputable section
namespace Zolotarev.Cut.LocalRow.AtSeven

open Set MeasureTheory

def m : ℝ := 1.30

def upperRow (s : Rates) (u : ℝ) : LocalRow :=
  ⟨s,u,0.095,0.1315,0.587,0.184,0.450,0.837,0.892,true,a⟩

def lowerRow (s : Rates) (u : ℝ) : LocalRow :=
  ⟨s,u,0.040,0.1276,0.570,0.073,0.073,0.569,0.631,false,a⟩

def upperA := upperRow ⟨0.852,0.795,0.246,0.034,0.268,0.005,0.010,0.41,0.838⟩ 0.48
def upperB := upperRow ⟨0.852,0.771,0.251,0.020,0.253,0.005,0.010,0.48,0.739⟩ 0.51
def lowerA := lowerRow ⟨0.931,0.783,0.217,0.004,0.237,0.002,0.002,0.41,0.689⟩ 0.425
def lowerB := lowerRow ⟨0.931,0.775,0.225,0.001,0.234,0.002,0.002,0.425,0.671⟩ 0.51

set_option maxHeartbeats 1200000

local macro "row_check" : tactic => `(tactic|
  (constructor
   · constructor
     · constructor <;> norm_num [upperA, upperB, lowerA, lowerB, upperRow, lowerRow, mem_Icc]
     all_goals norm_num [upperA, upperB, lowerA, lowerB, upperRow, lowerRow, mem_Icc]
   all_goals norm_num [upperA,upperB,lowerA,lowerB,upperRow,lowerRow,mem_Icc,mem_Ioo,
     a,m,fee,cap,Rates.q₀,Rates.q₁,Rates.qm,Rates.qp,stairPrice,clipped,min_def]))

theorem upperA_safe : upperA.Safe 7 m := by row_check
theorem upperB_safe : upperB.Safe 7 m := by row_check
theorem lowerA_safe : lowerA.Safe 7 m := by row_check
theorem lowerB_safe : lowerB.Safe 7 m := by row_check

end Zolotarev.Cut.LocalRow.AtSeven
