module

public import Proof.SevenMesh

@[expose] public section

namespace Zolotarev.Seven.Direct.Grid

def model3 : Model := ⟨3,1495990000,1183000000,by decide,by decide,by decide⟩
def model4 : Model := ⟨4,1443100000,1074000000,by decide,by decide,by decide⟩

def test3 : Tests := ⟨model3,1733,5330,10000000,3260000,
  fun _ => 0,fun _ => 5330,475,520,0,520,true⟩

def test4 : Tests := ⟨model4,2000,9800,140000,43400,
  fun _ => 0,fun _ => 9800,495,580,0,580,true⟩

end Zolotarev.Seven.Direct.Grid
