module

public import Proof.MovingRow

@[expose] public section

/-! Rational bounds for the conditional variance comparison. -/

noncomputable section
namespace Zolotarev.Cut.LocalRow.AtThree

open Set MeasureTheory

def m : ℝ := 0.851

set_option maxHeartbeats 1500000

def row0 : LocalRow :=
  ⟨⟨0.90801,0.78662,0.27728,0.08496,0.3183,0.00344,0.00842,0.4085,0.73186⟩,
    0.44,0.056,0.14306,0.4,0.04386,0.10737,0.59781,0.51708,true,0.13763⟩

def row1 : LocalRow :=
  ⟨⟨0.90801,0.77209,0.27923,0.0725,0.30583,0.00346,0.00787,0.44,0.69289⟩,
    0.456,0.056,0.14354,0.4,0.04415,0.10035,0.59191,0.51025,true,0.13898⟩

def row2 : LocalRow :=
  ⟨⟨0.90801,0.76702,0.27942,0.06686,0.3002,0.00347,0.0076,0.456,0.67309⟩,
    0.46,0.056,0.14364,0.4,0.04421,0.09696,0.58904,0.50692,true,0.13945⟩

def row3 : LocalRow :=
  ⟨⟨0.96574,0.77835,0.255,0.05941,0.29274,0.00096,0.00096,0.4085,0.63095⟩,
    0.417,0.0164,0.13921,0.4,0.01217,0.01217,0.51203,0.41494,false,0.13763⟩

def row4 : LocalRow :=
  ⟨⟨0.96574,0.77388,0.2621,0.05691,0.29024,0.00098,0.00098,0.417,0.62189⟩,
    0.46,0.0164,0.14071,0.4,0.01243,0.01243,0.51228,0.41525,false,0.13805⟩

local macro "certify_row" : tactic => `(tactic|
  (constructor
   · constructor
     · constructor
       · constructor <;> norm_num [row0,row1,row2,row3,row4, mem_Icc]
       all_goals norm_num [row0,row1,row2,row3,row4, mem_Icc]
     all_goals norm_num [row0,row1,row2,row3,row4,mem_Icc,mem_Ioo,m,fee,cap,Rates.q₀,Rates.q₁,Rates.qm,Rates.qp,
       stairPrice,clipped,min_def]
   all_goals norm_num [row0,row1,row2,row3,row4]))

theorem checked0 : row0.Compact 3 m 0.28 0.581 := by certify_row
theorem checked1 : row1.Compact 3 m 0.28 0.581 := by certify_row
theorem checked2 : row2.Compact 3 m 0.28 0.581 := by certify_row
theorem checked3 : row3.Compact 3 m 0.28 0.581 := by certify_row
theorem checked4 : row4.Compact 3 m 0.28 0.581 := by certify_row

end Zolotarev.Cut.LocalRow.AtThree
