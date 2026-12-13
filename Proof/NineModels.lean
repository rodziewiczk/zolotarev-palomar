module

public import Proof.SevenMesh

@[expose] public section

namespace Zolotarev.Seven.Direct.Grid

def model9 : Model := ⟨9,1319419500,782330000,by decide,by decide,by decide⟩

def test9M : Tests := ⟨model9,27000,29300,1051200,385791,
  fun _ => 0,fun _ => 29300,463,525,0,525,true⟩

def test9T : Tests := ⟨model9,27000,29300,77220,454250,
  fun _ => 77220,fun _ => 540172,463,525,0,525,false⟩

end Zolotarev.Seven.Direct.Grid
