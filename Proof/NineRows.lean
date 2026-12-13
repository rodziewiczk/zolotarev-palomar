module

public import Proof.MovingRow

@[expose] public section

/-! Rational bounds for the conditional variance comparison. -/

noncomputable section
namespace Zolotarev.Cut.LocalRow.AtNine

open Set MeasureTheory

def m : ℝ := 1.445

set_option maxHeartbeats 1500000

def row0 : LocalRow :=
  ⟨⟨0.8749,0.8203,0.2217,0.0244,0.2577,0.003,0.0081,0.367,0.8504⟩,
    0.393,0.07904,0.1668,0.5684,0.1932,0.5265,0.8812,0.9218,true,0.154⟩

def row1 : LocalRow :=
  ⟨⟨0.8362,0.8077,0.2278,0.0264,0.2597,0.0042,0.0105,0.393,0.8961⟩,
    0.402,0.1064,0.1693,0.577,0.268,0.682,0.9655,1.0075,true,0.154⟩

def row2 : LocalRow :=
  ⟨⟨0.8192,0.8051,0.2305,0.0276,0.261,0.0047,0.0116,0.402,0.9198⟩,
    0.406,0.11856,0.1705,0.581,0.3027,0.753,1.0015,1.0443,true,0.154⟩

def row3 : LocalRow :=
  ⟨⟨0.815,0.8034,0.2311,0.0274,0.2607,0.0048,0.0119,0.406,0.923⟩,
    0.407,0.1216,0.1708,0.582,0.3115,0.7673,1.0087,1.0517,true,0.154⟩

def row4 : LocalRow :=
  ⟨⟨0.8112,0.8035,0.2317,0.0279,0.2613,0.005,0.0121,0.407,0.9297⟩,
    0.408,0.1243,0.171,0.5829,0.3194,0.7848,1.0173,1.0605,true,0.154⟩

def row5 : LocalRow :=
  ⟨⟨0.8112,0.803,0.232,0.0276,0.2609,0.005,0.0121,0.408,0.9282⟩,
    0.411,0.1243,0.171,0.5829,0.3194,0.7829,1.0164,1.0596,true,0.154⟩

def row6 : LocalRow :=
  ⟨⟨0.8112,0.8013,0.2327,0.0267,0.26,0.005,0.012,0.411,0.9235⟩,
    0.419,0.1243,0.171,0.5829,0.3194,0.7772,1.0136,1.0569,true,0.154⟩

def row7 : LocalRow :=
  ⟨⟨0.8112,0.797,0.2349,0.0243,0.2576,0.005,0.0118,0.419,0.9109⟩,
    0.442,0.1243,0.171,0.5829,0.3194,0.7623,1.0062,1.0498,true,0.154⟩

def row8 : LocalRow :=
  ⟨⟨0.8112,0.7871,0.235,0.0179,0.2512,0.005,0.0112,0.442,0.8749⟩,
    0.453,0.1243,0.171,0.5829,0.3194,0.7227,0.9863,1.0308,true,0.154⟩

def row9 : LocalRow :=
  ⟨⟨0.986,0.8037,0.1977,0,0.2201,0.0001,0.0001,0.367,0.6398⟩,
    0.368,0.00265,0.1603,0.5462,0.006,0.006,0.506,0.5517,false,0.154⟩

def row10 : LocalRow :=
  ⟨⟨0.9821,0.8034,0.1981,0,0.2205,0.0002,0.0002,0.368,0.6455⟩,
    0.369,0.0053,0.1605,0.5469,0.012,0.012,0.5119,0.5578,false,0.154⟩

def row11 : LocalRow :=
  ⟨⟨0.9782,0.8031,0.1985,0,0.221,0.0003,0.0003,0.369,0.6513⟩,
    0.37,0.00795,0.1607,0.5477,0.0181,0.0181,0.5178,0.564,false,0.154⟩

def row12 : LocalRow :=
  ⟨⟨0.9703,0.8034,0.1993,0,0.2221,0.0005,0.0005,0.37,0.6639⟩,
    0.372,0.01325,0.1611,0.5491,0.0303,0.0303,0.5295,0.5761,false,0.154⟩

def row13 : LocalRow :=
  ⟨⟨0.9625,0.803,0.2001,0,0.2229,0.0007,0.0007,0.372,0.6755⟩,
    0.374,0.01855,0.1616,0.5506,0.0426,0.0426,0.541,0.5881,false,0.154⟩

def row14 : LocalRow :=
  ⟨⟨0.9616,0.8016,0.202,0,0.2228,0.0007,0.0007,0.374,0.6751⟩,
    0.406,0.0192,0.1616,0.5508,0.0441,0.0441,0.5424,0.5895,false,0.154⟩

def row15 : LocalRow :=
  ⟨⟨0.9616,0.7804,0.205,0,0.2183,0.0007,0.0007,0.406,0.6406⟩,
    0.453,0.0192,0.1616,0.5508,0.0441,0.0441,0.5424,0.5895,false,0.154⟩
local macro "certify_row" : tactic => `(tactic|
  (constructor
   · constructor
     · constructor
       · constructor <;> norm_num [row0,row1,row2,row3,row4,row5,row6,row7,row8,row9,row10,row11,row12,row13,row14,row15, mem_Icc]
       all_goals norm_num [row0,row1,row2,row3,row4,row5,row6,row7,row8,row9,row10,row11,row12,row13,row14,row15, mem_Icc]
     all_goals norm_num [row0,row1,row2,row3,row4,row5,row6,row7,row8,row9,row10,row11,row12,row13,row14,row15,mem_Icc,mem_Ioo,m,fee,cap,Rates.q₀,Rates.q₁,Rates.qm,Rates.qp,
       stairPrice,clipped,min_def]
   all_goals norm_num [row0,row1,row2,row3,row4,row5,row6,row7,row8,row9,row10,row11,row12,row13,row14,row15]))

theorem checked0 : row0.Scaled 9 m 0.32 1.19 := by certify_row
theorem checked1 : row1.Scaled 9 m 0.32 1.19 := by certify_row
theorem checked2 : row2.Scaled 9 m 0.32 1.19 := by certify_row
theorem checked3 : row3.Scaled 9 m 0.32 1.19 := by certify_row
theorem checked4 : row4.Scaled 9 m 0.32 1.19 := by certify_row
theorem checked5 : row5.Scaled 9 m 0.32 1.19 := by certify_row
theorem checked6 : row6.Scaled 9 m 0.32 1.19 := by certify_row
theorem checked7 : row7.Scaled 9 m 0.32 1.19 := by certify_row
theorem checked8 : row8.Scaled 9 m 0.32 1.19 := by certify_row
theorem checked9 : row9.Scaled 9 m 0.32 1.19 := by certify_row
theorem checked10 : row10.Scaled 9 m 0.32 1.19 := by certify_row
theorem checked11 : row11.Scaled 9 m 0.32 1.19 := by certify_row
theorem checked12 : row12.Scaled 9 m 0.32 1.19 := by certify_row
theorem checked13 : row13.Scaled 9 m 0.32 1.19 := by certify_row
theorem checked14 : row14.Scaled 9 m 0.32 1.19 := by certify_row
theorem checked15 : row15.Scaled 9 m 0.32 1.19 := by certify_row

end Zolotarev.Cut.LocalRow.AtNine
