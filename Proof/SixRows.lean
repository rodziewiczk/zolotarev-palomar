module

public import Proof.MovingRow

@[expose] public section

/-! Rational bounds for the conditional variance comparison. -/

noncomputable section
namespace Zolotarev.Cut.LocalRow.AtSix

open Set MeasureTheory

def m : ℝ := 1.187

set_option maxHeartbeats 1500000

def row0 : LocalRow :=
  ⟨⟨0.8599,0.8143,0.242,0.0509,0.2843,0.0042,0.011,0.378,0.8669⟩,
    0.41,0.0896,0.1573,0.4975,0.1477,0.3908,0.8005,0.799,true,0.1454⟩

def row1 : LocalRow :=
  ⟨⟨0.8206,0.8001,0.2515,0.05,0.2833,0.0057,0.0138,0.41,0.9046⟩,
    0.436,0.1176,0.1597,0.5053,0.2,0.4879,0.8591,0.8622,true,0.1454⟩

def row2 : LocalRow :=
  ⟨⟨0.8206,0.7877,0.2533,0.0409,0.2742,0.0057,0.0129,0.436,0.8647⟩,
    0.459,0.1176,0.1597,0.5053,0.2,0.4588,0.842,0.8451,true,0.1454⟩

def row3 : LocalRow :=
  ⟨⟨0.8206,0.7802,0.2545,0.0338,0.2672,0.0057,0.0123,0.459,0.8295⟩,
    0.475,0.1176,0.1597,0.5053,0.2,0.4358,0.8282,0.8314,true,0.1454⟩

def row4 : LocalRow :=
  ⟨⟨0.9782,0.7963,0.2116,0.007,0.2403,0.0004,0.0004,0.378,0.642⟩,
    0.381,0.00795,0.1506,0.4766,0.0121,0.0121,0.512,0.4892,false,0.1454⟩

def row5 : LocalRow :=
  ⟨⟨0.9664,0.7957,0.213,0.0083,0.2416,0.0007,0.0007,0.381,0.6591⟩,
    0.384,0.0159,0.1513,0.4785,0.0243,0.0243,0.5238,0.5033,false,0.1454⟩

def row6 : LocalRow :=
  ⟨⟨0.9547,0.7952,0.2144,0.0095,0.2429,0.0011,0.0011,0.384,0.6763⟩,
    0.387,0.02385,0.1519,0.4804,0.0367,0.0367,0.5355,0.5172,false,0.1454⟩

def row7 : LocalRow :=
  ⟨⟨0.9525,0.7935,0.2166,0.0093,0.2426,0.0011,0.0011,0.387,0.677⟩,
    0.411,0.0254,0.152,0.4808,0.0391,0.0391,0.5377,0.5199,false,0.1454⟩

def row8 : LocalRow :=
  ⟨⟨0.9525,0.7789,0.2227,0.0049,0.2382,0.0011,0.0011,0.411,0.6505⟩,
    0.475,0.0254,0.152,0.4808,0.0391,0.0391,0.5377,0.5199,false,0.1454⟩
local macro "certify_row" : tactic => `(tactic|
  (constructor
   · constructor
     · constructor
       · constructor <;> norm_num [row0,row1,row2,row3,row4,row5,row6,row7,row8, mem_Icc]
       all_goals norm_num [row0,row1,row2,row3,row4,row5,row6,row7,row8, mem_Icc]
     all_goals norm_num [row0,row1,row2,row3,row4,row5,row6,row7,row8,mem_Icc,mem_Ioo,m,fee,cap,Rates.q₀,Rates.q₁,Rates.qm,Rates.qp,
       stairPrice,clipped,min_def]
   all_goals norm_num [row0,row1,row2,row3,row4,row5,row6,row7,row8]))

theorem checked0 : row0.Scaled 6 m 0.30 0.901 := by certify_row
theorem checked1 : row1.Scaled 6 m 0.30 0.901 := by certify_row
theorem checked2 : row2.Scaled 6 m 0.30 0.901 := by certify_row
theorem checked3 : row3.Scaled 6 m 0.30 0.901 := by certify_row
theorem checked4 : row4.Scaled 6 m 0.30 0.901 := by certify_row
theorem checked5 : row5.Scaled 6 m 0.30 0.901 := by certify_row
theorem checked6 : row6.Scaled 6 m 0.30 0.901 := by certify_row
theorem checked7 : row7.Scaled 6 m 0.30 0.901 := by certify_row
theorem checked8 : row8.Scaled 6 m 0.30 0.901 := by certify_row

end Zolotarev.Cut.LocalRow.AtSix
