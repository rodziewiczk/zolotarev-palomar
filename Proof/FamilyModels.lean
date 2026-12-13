module

public import Proof.SevenMesh

@[expose] public section

/-! Common affine tests on the second moment. Only the sample size,
a square root bound and the quadratic allowance depend on the row. -/

namespace Zolotarev.Seven.Direct.Grid

def familyTests (m : Model) (k : ℕ) : Tests :=
  ⟨m,k*m.n,1927*m.n,99280*m.n,37528*m.n,
    fun _ => 43654*m.n,fun _ => 20735*m.n,454,520,0,520,true⟩

def model8 : Model := ⟨8,1338843500,829270000,by decide,by decide,by decide⟩
def test8 : Tests := familyTests model8 2829

def model10 : Model := ⟨10,1306586500,751270000,by decide,by decide,by decide⟩
def test10 : Tests := familyTests model10 3163

def model11 : Model := ⟨11,1293333500,719070000,by decide,by decide,by decide⟩
def test11 : Tests := familyTests model11 3317

def model12 : Model := ⟨12,1281794000,690900000,by decide,by decide,by decide⟩
def test12 : Tests := familyTests model12 3465

def model13 : Model := ⟨13,1272093000,666980000,by decide,by decide,by decide⟩
def test13 : Tests := familyTests model13 3606

def model14 : Model := ⟨14,1262005500,642190000,by decide,by decide,by decide⟩
def test14 : Tests := familyTests model14 3742

def model15 : Model := ⟨15,1254795000,624760000,by decide,by decide,by decide⟩
def test15 : Tests := familyTests model15 3873

def model16 : Model := ⟨16,1246739500,604870000,by decide,by decide,by decide⟩
def test16 : Tests := familyTests model16 4000

def model17 : Model := ⟨17,1240082500,588450000,by decide,by decide,by decide⟩
def test17 : Tests := familyTests model17 4124

def model18 : Model := ⟨18,1233777500,572970000,by decide,by decide,by decide⟩
def test18 : Tests := familyTests model18 4243

end Zolotarev.Seven.Direct.Grid
