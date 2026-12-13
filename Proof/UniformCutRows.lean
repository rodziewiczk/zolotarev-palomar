module

public import Proof.MovingRow

@[expose] public section

/-! Rational bounds for the conditional variance comparison. -/

noncomputable section
namespace Zolotarev.Cut.LocalRow.AtUniform

open Set MeasureTheory

def m : ℝ := 2.1

set_option maxHeartbeats 1500000

def row0 : LocalRow :=
  ⟨⟨0.84809,0.82205,0.20407,0,0.22824,0.00259,0.00699,0.3705,0.90308⟩,
    0.39,0.098,0.15794,0.58861,0.51608,1.39293,1.28177,1.31887,true,0.14488⟩

def row1 : LocalRow :=
  ⟨⟨0.84809,0.80766,0.20729,0,0.22395,0.00259,0.00664,0.39,0.8751⟩,
    0.45,0.098,0.15794,0.58861,0.51608,1.32329,1.25431,1.29219,true,0.14632⟩

def row2 : LocalRow :=
  ⟨⟨0.84809,0.77808,0.20835,0,0.21353,0.00259,0.00575,0.45,0.78903⟩,
    0.494,0.098,0.15794,0.58861,0.51608,1.14685,1.18189,1.22202,true,0.14924⟩

def row3 : LocalRow :=
  ⟨⟨0.95751,0.80482,0.18558,0,0.19628,0.00054,0.00054,0.3705,0.68615⟩,
    0.42,0.022,0.15168,0.56527,0.10686,0.10686,0.59738,0.65299,false,0.14488⟩

def row4 : LocalRow :=
  ⟨⟨0.95751,0.77353,0.18835,0,0.19279,0.00054,0.00054,0.42,0.63219⟩,
    0.494,0.022,0.15168,0.56527,0.10686,0.10686,0.59738,0.65299,false,0.14806⟩

local macro "certify_row" : tactic => `(tactic|
  (constructor
   · constructor
     · constructor
       · constructor <;> norm_num [row0,row1,row2,row3,row4, mem_Icc]
       all_goals norm_num [row0,row1,row2,row3,row4, mem_Icc]
     all_goals norm_num [row0,row1,row2,row3,row4,mem_Icc,mem_Ioo,m,fee,cap,Rates.q₀,Rates.q₁,Rates.qm,Rates.qp,
       stairPrice,clipped,min_def]
   all_goals norm_num [row0,row1,row2,row3,row4]))

theorem checked0 : row0.Scaled 19 m 0.30 1.25 := by certify_row
theorem checked1 : row1.Scaled 19 m 0.30 1.25 := by certify_row
theorem checked2 : row2.Scaled 19 m 0.30 1.25 := by certify_row
theorem checked3 : row3.Scaled 19 m 0.30 1.25 := by certify_row
theorem checked4 : row4.Scaled 19 m 0.30 1.25 := by certify_row

end Zolotarev.Cut.LocalRow.AtUniform
