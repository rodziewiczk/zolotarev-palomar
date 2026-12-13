module

public import Proof.MovingRow

@[expose] public section

/-! Rational bounds for the conditional variance comparison. -/

noncomputable section
namespace Zolotarev.Cut.LocalRow.AtFamily

open Set MeasureTheory

def m : ℝ := 1.37

set_option maxHeartbeats 1500000

def row0 : LocalRow :=
  ⟨⟨0.856,0.8149,0.2309,0.0334,0.2667,0.0038,0.0099,0.378,0.8753⟩,
    0.411,0.0924,0.1575,0.5653,0.2037,0.5389,0.8883,0.9266,true,0.1454⟩

def row1 : LocalRow :=
  ⟨⟨0.805,0.8024,0.2394,0.0353,0.2686,0.0054,0.0132,0.411,0.9374⟩,
    0.424,0.1288,0.1608,0.577,0.2957,0.7195,0.9847,1.0259,true,0.1454⟩

def row2 : LocalRow :=
  ⟨⟨0.8041,0.7959,0.2403,0.0313,0.2646,0.0055,0.0128,0.424,0.9185⟩,
    0.436,0.1294,0.1608,0.5772,0.2973,0.7012,0.9753,1.0171,true,0.1454⟩

def row3 : LocalRow :=
  ⟨⟨0.8041,0.7907,0.241,0.0277,0.261,0.0055,0.0125,0.436,0.8994⟩,
    0.447,0.1294,0.1608,0.5772,0.2973,0.6819,0.9654,1.0076,true,0.1454⟩

def row4 : LocalRow :=
  ⟨⟨0.8041,0.7867,0.2418,0.0245,0.2579,0.0055,0.0122,0.447,0.8818⟩,
    0.457,0.1294,0.1608,0.5772,0.2973,0.6652,0.9567,0.9992,true,0.1454⟩

def row5 : LocalRow :=
  ⟨⟨0.8041,0.7837,0.2423,0.0219,0.2552,0.0055,0.0119,0.457,0.8659⟩,
    0.465,0.1294,0.1608,0.5772,0.2973,0.6506,0.949,0.9919,true,0.1454⟩

def row6 : LocalRow :=
  ⟨⟨0.8041,0.7817,0.2427,0.0198,0.2532,0.0055,0.0117,0.465,0.8531⟩,
    0.471,0.1294,0.1608,0.5772,0.2973,0.6394,0.9431,0.9862,true,0.1454⟩

def row7 : LocalRow :=
  ⟨⟨0.8041,0.7805,0.2429,0.0183,0.2517,0.0055,0.0116,0.471,0.8436⟩,
    0.475,0.1294,0.1608,0.5772,0.2973,0.6313,0.9388,0.9821,true,0.1454⟩

def row8 : LocalRow :=
  ⟨⟨0.9664,0.7979,0.204,0,0.2275,0.0006,0.0006,0.378,0.6622⟩,
    0.384,0.0159,0.1513,0.5429,0.0324,0.0324,0.5315,0.572,false,0.1454⟩

def row9 : LocalRow :=
  ⟨⟨0.9487,0.7961,0.2071,0,0.2292,0.0011,0.0011,0.384,0.687⟩,
    0.406,0.028,0.1522,0.5463,0.0577,0.0577,0.5548,0.5968,false,0.1454⟩

def row10 : LocalRow :=
  ⟨⟨0.9487,0.7822,0.2124,0,0.2258,0.0011,0.0011,0.406,0.6625⟩,
    0.475,0.028,0.1522,0.5463,0.0577,0.0577,0.5548,0.5968,false,0.1454⟩
local macro "certify_row" : tactic => `(tactic|
  (constructor
   · constructor
     · constructor
       · constructor <;> norm_num [row0,row1,row2,row3,row4,row5,row6,row7,row8,row9,row10, mem_Icc]
       all_goals norm_num [row0,row1,row2,row3,row4,row5,row6,row7,row8,row9,row10, mem_Icc]
     all_goals norm_num [row0,row1,row2,row3,row4,row5,row6,row7,row8,row9,row10,mem_Icc,mem_Ioo,m,fee,cap,Rates.q₀,Rates.q₁,Rates.qm,Rates.qp,
       stairPrice,clipped,min_def]
   all_goals norm_num [row0,row1,row2,row3,row4,row5,row6,row7,row8,row9,row10]))

theorem checked0 : row0.Scaled 8 m 0.30 1.16 := by certify_row
theorem checked1 : row1.Scaled 8 m 0.30 1.16 := by certify_row
theorem checked2 : row2.Scaled 8 m 0.30 1.16 := by certify_row
theorem checked3 : row3.Scaled 8 m 0.30 1.16 := by certify_row
theorem checked4 : row4.Scaled 8 m 0.30 1.16 := by certify_row
theorem checked5 : row5.Scaled 8 m 0.30 1.16 := by certify_row
theorem checked6 : row6.Scaled 8 m 0.30 1.16 := by certify_row
theorem checked7 : row7.Scaled 8 m 0.30 1.16 := by certify_row
theorem checked8 : row8.Scaled 8 m 0.30 1.16 := by certify_row
theorem checked9 : row9.Scaled 8 m 0.30 1.16 := by certify_row
theorem checked10 : row10.Scaled 8 m 0.30 1.16 := by certify_row

end Zolotarev.Cut.LocalRow.AtFamily
