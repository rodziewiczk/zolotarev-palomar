module

public import Proof.MovingRow

@[expose] public section

/-! Rational bounds for the conditional variance comparison. -/

noncomputable section
namespace Zolotarev.Cut.LocalRow.AtFour

open Set MeasureTheory

def m : ℝ := 0.957

set_option maxHeartbeats 1500000

def row0 : LocalRow :=
  ⟨⟨0.95868,0.81678,0.23582,0.05762,0.29095,0.00105,0.00294,0.3558,0.70002⟩,
    0.3605,0.0212,0.20384,0.44928,0.01998,0.05616,0.55332,0.50795,true,0.20107⟩

def row1 : LocalRow :=
  ⟨⟨0.94973,0.81406,0.23814,0.05962,0.29295,0.00136,0.00377,0.3605,0.7113⟩,
    0.363,0.0273,0.20478,0.45137,0.02596,0.07202,0.56747,0.52513,true,0.20166⟩

def row2 : LocalRow :=
  ⟨⟨0.94973,0.81197,0.23919,0.05899,0.29232,0.00137,0.00378,0.363,0.70852⟩,
    0.371,0.0273,0.20572,0.45344,0.0262,0.07218,0.56761,0.52706,true,0.20196⟩

def row3 : LocalRow :=
  ⟨⟨0.98777,0.81269,0.22894,0.04447,0.27781,0.00008,0.00008,0.3558,0.64808⟩,
    0.365,0.0015,0.20236,0.44602,0.0014,0.0014,0.5014,0.44759,false,0.20107⟩

def row4 : LocalRow :=
  ⟨⟨0.98777,0.80498,0.22964,0.04185,0.27518,0.00008,0.00008,0.365,0.63882⟩,
    0.371,0.0015,0.20305,0.44754,0.00141,0.00141,0.50141,0.44912,false,0.2022⟩

local macro "certify_row" : tactic => `(tactic|
  (constructor
   · constructor
     · constructor
       · constructor <;> norm_num [row0,row1,row2,row3,row4, mem_Icc]
       all_goals norm_num [row0,row1,row2,row3,row4, mem_Icc]
     all_goals norm_num [row0,row1,row2,row3,row4,mem_Icc,mem_Ioo,m,fee,cap,Rates.q₀,Rates.q₁,Rates.qm,Rates.qp,
       stairPrice,clipped,min_def]
   all_goals norm_num [row0,row1,row2,row3,row4]))

theorem checked0 : row0.Compact 4 m 0.42 0.857 := by certify_row
theorem checked1 : row1.Compact 4 m 0.42 0.857 := by certify_row
theorem checked2 : row2.Compact 4 m 0.42 0.857 := by certify_row
theorem checked3 : row3.Compact 4 m 0.42 0.857 := by certify_row
theorem checked4 : row4.Compact 4 m 0.42 0.857 := by certify_row

end Zolotarev.Cut.LocalRow.AtFour
