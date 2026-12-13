module

public import Proof.MovingRow

@[expose] public section

/-! Rational bounds for the conditional variance comparison. -/

noncomputable section
namespace Zolotarev.Cut.LocalRow.AtProjected

open Set MeasureTheory

def m : ℝ := 2.1

set_option maxHeartbeats 1500000

def row0 : LocalRow :=
  ⟨⟨0.86933,0.81189,0.20179,0.05699,0.22366,0.00216,0.00569,0.379,0.84584⟩,
    0.385,0.083,0.13576,0.71972,0.42994,1.13441,1.17661,1.28546,true,0.12613⟩

def row1 : LocalRow :=
  ⟨⟨0.79921,0.81996,0.21084,0.06895,0.23562,0.00366,0.00949,0.385,0.99238⟩,
    0.399,0.133,0.13962,0.74018,0.72867,1.89265,1.46378,1.56222,true,0.12651⟩

def row2 : LocalRow :=
  ⟨⟨0.79921,0.81054,0.21192,0.06556,0.23222,0.00366,0.00916,0.399,0.96978⟩,
    0.422,0.133,0.13962,0.74018,0.72867,1.82625,1.44092,1.54082,true,0.12732⟩

def row3 : LocalRow :=
  ⟨⟨0.79921,0.79772,0.21256,0.06058,0.22725,0.00366,0.00866,0.422,0.93267⟩,
    0.443,0.133,0.13962,0.74018,0.72867,1.72671,1.40596,1.50817,true,0.1284⟩

def row4 : LocalRow :=
  ⟨⟨0.79921,0.78889,0.21317,0.05658,0.22325,0.00366,0.00825,0.443,0.89879⟩,
    0.461,0.133,0.13962,0.74018,0.72867,1.64486,1.37654,1.48079,true,0.12915⟩

def row5 : LocalRow :=
  ⟨⟨0.79921,0.78351,0.21357,0.05351,0.22018,0.00366,0.00793,0.461,0.86974⟩,
    0.474,0.133,0.13962,0.74018,0.72867,1.58063,1.35301,1.45894,true,0.1296⟩

def row6 : LocalRow :=
  ⟨⟨0.79921,0.78087,0.21358,0.05147,0.21814,0.00366,0.00771,0.474,0.84876⟩,
    0.48,0.133,0.13962,0.74018,0.72867,1.53728,1.3369,1.44401,true,0.12982⟩

def row7 : LocalRow :=
  ⟨⟨0.96559,0.79726,0.18556,0.03066,0.19732,0.0004,0.0004,0.379,0.66268⟩,
    0.385,0.0165,0.13109,0.69496,0.07969,0.07969,0.57419,0.75011,false,0.12613⟩

def row8 : LocalRow :=
  ⟨⟨0.95017,0.79516,0.18688,0.03202,0.19869,0.00067,0.00067,0.385,0.68327⟩,
    0.39,0.027,0.1318,0.6987,0.13181,0.13181,0.61791,0.7874,false,0.12651⟩

def row9 : LocalRow :=
  ⟨⟨0.9341,0.79407,0.18856,0.03345,0.20012,0.00095,0.00095,0.39,0.70639⟩,
    0.404,0.038,0.13255,0.70269,0.18763,0.18763,0.66154,0.82548,false,0.12681⟩

def row10 : LocalRow :=
  ⟨⟨0.9341,0.78533,0.19176,0.03229,0.19896,0.00095,0.00095,0.404,0.69018⟩,
    0.48,0.038,0.13255,0.70269,0.18763,0.18763,0.66154,0.82548,false,0.12758⟩

local macro "certify_row" : tactic => `(tactic|
  (constructor
   · constructor
     · constructor
       · constructor <;> norm_num [row0,row1,row2,row3,row4,row5,row6,row7,row8,row9,row10, mem_Icc]
       all_goals norm_num [row0,row1,row2,row3,row4,row5,row6,row7,row8,row9,row10, mem_Icc]
     all_goals norm_num [row0,row1,row2,row3,row4,row5,row6,row7,row8,row9,row10,mem_Icc,mem_Ioo,m,fee,cap,Rates.q₀,Rates.q₁,Rates.qm,Rates.qp,
       stairPrice,clipped,min_def]
   all_goals norm_num [row0,row1,row2,row3,row4,row5,row6,row7,row8,row9,row10]))

theorem checked0 : row0.Scaled 19 m 0.26 1.9 := by certify_row
theorem checked1 : row1.Scaled 19 m 0.26 1.9 := by certify_row
theorem checked2 : row2.Scaled 19 m 0.26 1.9 := by certify_row
theorem checked3 : row3.Scaled 19 m 0.26 1.9 := by certify_row
theorem checked4 : row4.Scaled 19 m 0.26 1.9 := by certify_row
theorem checked5 : row5.Scaled 19 m 0.26 1.9 := by certify_row
theorem checked6 : row6.Scaled 19 m 0.26 1.9 := by certify_row
theorem checked7 : row7.Scaled 19 m 0.26 1.9 := by certify_row
theorem checked8 : row8.Scaled 19 m 0.26 1.9 := by certify_row
theorem checked9 : row9.Scaled 19 m 0.26 1.9 := by certify_row
theorem checked10 : row10.Scaled 19 m 0.26 1.9 := by certify_row

end Zolotarev.Cut.LocalRow.AtProjected
