module

public import Proof.TileMerge
public import Proof.TileProof01
public import Proof.TileProof02
public import Proof.TileProof03
public import Proof.TileProof04
public import Proof.TileProof05
public import Proof.TileProof06
public import Proof.TileProof07
public import Proof.TileProof08
public import Proof.TileProof09
public import Proof.TileProof10
public import Proof.TileProof11
public import Proof.TileProof12
public import Proof.TileProof13
public import Proof.TileProof14
public import Proof.TileProof15
public import Proof.TileProof16
public import Proof.TileProof17
public import Proof.TileProof18
public import Proof.TileProof19
public import Proof.TileProof20
public import Proof.TileProof21
public import Proof.TileProof22
public import Proof.TileProof23
public import Proof.TileProof24
public import Proof.TileProof25
public import Proof.TileProof26
public import Proof.TileProof27
public import Proof.TileProof28
public import Proof.TileProof29
public import Proof.TileProof30
public import Proof.TileProof31
public import Proof.TileProof32
public import Proof.TileProof33
public import Proof.TileProof34
public import Proof.TileProof35
public import Proof.TileProof36
public import Proof.TileProof37
public import Proof.TileProof38

@[expose] public section

/-! The finite covering includes the unbounded end of each index range. -/
namespace Zolotarev.Projection

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

theorem band1 : Region 19 24 1530000000 3500000000 :=
  (Region.join
    (Region.join
    (Region.join (region checkRow1)
    (Region.join (region checkRow2) (region checkRow3)))
    (Region.join (region checkRow4)
    (Region.join (region checkRow5) (region checkRow6))))
    (Region.join
    (Region.join (region checkRow7)
    (Region.join (region checkRow8) (region checkRow9)))
    (Region.join (region checkRow10)
    (Region.join (region checkRow11) (region checkRow12)))))

theorem band2 : Region 25 43 1530000000 3500000000 :=
  (Region.join
    (Region.join
    (Region.join (region checkRow13) (region checkRow14))
    (Region.join (region checkRow15)
    (Region.join (region checkRow16) (region checkRow17))))
    (Region.join
    (Region.join (region checkRow18) (region checkRow19))
    (Region.join (region checkRow20)
    (Region.join (region checkRow21) (region checkRow22)))))

theorem band3 : Region 44 90 1530000000 3500000000 :=
  (Region.join
    (Region.join (region checkRow23)
    (Region.join (region checkRow24) (region checkRow25)))
    (Region.join (region checkRow26)
    (Region.join (region checkRow27) (region checkRow28))))

theorem band4 : Region 91 0 1530000000 3500000000 :=
  (Region.join
    (Region.join (region checkRow29)
    (Region.join (region checkRow30) (region checkRow31)))
    (Region.join (region checkRow32)
    (Region.join (region checkRow33) (region checkRow34))))

theorem slab1 : Region 19 0 1530000000 3500000000 :=
  (Region.extend band1 (Region.extend band2 (Region.extend band3 band4)))

theorem band5 : Region 19 19 3500000000 4600000000 :=
  (Region.join
    (Region.join
    (Region.join
    (Region.join (region checkRow35)
    (Region.join (region checkRow36) (region checkRow37)))
    (Region.join (region checkRow38)
    (Region.join (region checkRow39) (region checkRow40))))
    (Region.join
    (Region.join (region checkRow41)
    (Region.join (region checkRow42) (region checkRow43)))
    (Region.join
    (Region.join (region checkRow44) (region checkRow45))
    (Region.join (region checkRow46) (region checkRow47)))))
    (Region.join
    (Region.join
    (Region.join (region checkRow48)
    (Region.join (region checkRow49) (region checkRow50)))
    (Region.join (region checkRow51)
    (Region.join (region checkRow52) (region checkRow53))))
    (Region.join
    (Region.join (region checkRow54)
    (Region.join (region checkRow55) (region checkRow56)))
    (Region.join
    (Region.join (region checkRow57) (region checkRow58))
    (Region.join (region checkRow59) (region checkRow60))))))

theorem band6 : Region 20 20 3500000000 4600000000 :=
  (Region.join
    (Region.join
    (Region.join
    (Region.join (region checkRow61)
    (Region.join (region checkRow62) (region checkRow63)))
    (Region.join (region checkRow64)
    (Region.join (region checkRow65) (region checkRow66))))
    (Region.join
    (Region.join (region checkRow67)
    (Region.join (region checkRow68) (region checkRow69)))
    (Region.join (region checkRow70)
    (Region.join (region checkRow71) (region checkRow72)))))
    (Region.join
    (Region.join
    (Region.join (region checkRow73)
    (Region.join (region checkRow74) (region checkRow75)))
    (Region.join (region checkRow76)
    (Region.join (region checkRow77) (region checkRow78))))
    (Region.join
    (Region.join (region checkRow79)
    (Region.join (region checkRow80) (region checkRow81)))
    (Region.join (region checkRow82)
    (Region.join (region checkRow83) (region checkRow84))))))

theorem band7 : Region 21 22 3500000000 4600000000 :=
  (Region.join
    (Region.join
    (Region.join
    (Region.join (region checkRow85) (region checkRow86))
    (Region.join (region checkRow87)
    (Region.join (region checkRow88) (region checkRow89))))
    (Region.join
    (Region.join (region checkRow90)
    (Region.join (region checkRow91) (region checkRow92)))
    (Region.join (region checkRow93)
    (Region.join (region checkRow94) (region checkRow95)))))
    (Region.join
    (Region.join
    (Region.join (region checkRow96)
    (Region.join (region checkRow97) (region checkRow98)))
    (Region.join (region checkRow99)
    (Region.join (region checkRow100) (region checkRow101))))
    (Region.join
    (Region.join (region checkRow102)
    (Region.join (region checkRow103) (region checkRow104)))
    (Region.join (region checkRow105)
    (Region.join (region checkRow106) (region checkRow107))))))

theorem band8 : Region 23 25 3500000000 4600000000 :=
  (Region.join
    (Region.join
    (Region.join
    (Region.join (region checkRow108) (region checkRow109))
    (Region.join (region checkRow110) (region checkRow111)))
    (Region.join
    (Region.join (region checkRow112) (region checkRow113))
    (Region.join (region checkRow114)
    (Region.join (region checkRow115) (region checkRow116)))))
    (Region.join
    (Region.join
    (Region.join (region checkRow117) (region checkRow118))
    (Region.join (region checkRow119) (region checkRow120)))
    (Region.join
    (Region.join (region checkRow121) (region checkRow122))
    (Region.join (region checkRow123)
    (Region.join (region checkRow124) (region checkRow125))))))

theorem band9 : Region 26 31 3500000000 4600000000 :=
  (Region.join
    (Region.join
    (Region.join (region checkRow126)
    (Region.join (region checkRow127) (region checkRow128)))
    (Region.join
    (Region.join (region checkRow129) (region checkRow130))
    (Region.join (region checkRow131) (region checkRow132))))
    (Region.join
    (Region.join
    (Region.join (region checkRow133) (region checkRow134))
    (Region.join (region checkRow135) (region checkRow136)))
    (Region.join
    (Region.join (region checkRow137) (region checkRow138))
    (Region.join (region checkRow139) (region checkRow140)))))

theorem band10 : Region 32 43 3500000000 4600000000 :=
  (Region.join
    (Region.join
    (Region.join (region checkRow141)
    (Region.join (region checkRow142) (region checkRow143)))
    (Region.join (region checkRow144)
    (Region.join (region checkRow145) (region checkRow146))))
    (Region.join
    (Region.join (region checkRow147)
    (Region.join (region checkRow148) (region checkRow149)))
    (Region.join (region checkRow150)
    (Region.join (region checkRow151) (region checkRow152)))))

theorem band11 : Region 44 70 3500000000 4600000000 :=
  (Region.join
    (Region.join
    (Region.join (region checkRow153) (region checkRow154))
    (Region.join (region checkRow155)
    (Region.join (region checkRow156) (region checkRow157))))
    (Region.join
    (Region.join (region checkRow158)
    (Region.join (region checkRow159) (region checkRow160)))
    (Region.join (region checkRow161)
    (Region.join (region checkRow162) (region checkRow163)))))

theorem band12 : Region 71 132 3500000000 4600000000 :=
  (Region.join
    (Region.join
    (Region.join (region checkRow164) (region checkRow165))
    (Region.join (region checkRow166) (region checkRow167)))
    (Region.join
    (Region.join (region checkRow168) (region checkRow169))
    (Region.join (region checkRow170)
    (Region.join (region checkRow171) (region checkRow172)))))

theorem band13 : Region 133 0 3500000000 4600000000 :=
  (Region.join
    (Region.join
    (Region.join (region checkRow173) (region checkRow174))
    (Region.join (region checkRow175) (region checkRow176)))
    (Region.join
    (Region.join (region checkRow177) (region checkRow178))
    (Region.join (region checkRow179) (region checkRow180))))

theorem slab2 : Region 19 0 3500000000 4600000000 :=
  (Region.extend band5 (Region.extend band6 (Region.extend band7 (Region.extend band8 (Region.extend band9 (Region.extend band10 (Region.extend band11 (Region.extend band12 band13))))))))

theorem band14 : Region 19 24 4600000000 5000000000 :=
  (Region.join
    (Region.join (region checkRow181) (region checkRow182))
    (Region.join (region checkRow183)
    (Region.join (region checkRow184) (region checkRow185))))

theorem band15 : Region 25 43 4600000000 5000000000 :=
  (Region.join (region checkRow186)
    (Region.join (region checkRow187) (region checkRow188)))

theorem band16 : Region 44 90 4600000000 5000000000 :=
  (region checkRow189)

theorem band17 : Region 91 192 4600000000 5000000000 :=
  (region checkRow190)

theorem band18 : Region 193 0 4600000000 5000000000 :=
  (region checkRow191)

theorem slab3 : Region 19 0 4600000000 5000000000 :=
  (Region.extend band14 (Region.extend band15 (Region.extend band16 (Region.extend band17 band18))))

theorem band19 : Region 19 23 5000000000 5300000000 :=
  (Region.join (region checkRow192)
    (Region.join (region checkRow193) (region checkRow194)))

theorem band20 : Region 24 32 5000000000 5300000000 :=
  (Region.join (region checkRow195)
    (Region.join (region checkRow196) (region checkRow197)))

theorem band21 : Region 33 54 5000000000 5300000000 :=
  (Region.join (region checkRow198)
    (Region.join (region checkRow199) (region checkRow200)))

theorem band22 : Region 55 100 5000000000 5300000000 :=
  (Region.join (region checkRow201) (region checkRow202))

theorem band23 : Region 101 200 5000000000 5300000000 :=
  (Region.join (region checkRow203) (region checkRow204))

theorem band24 : Region 201 512 5000000000 5300000000 :=
  (Region.join (region checkRow205) (region checkRow206))

theorem band25 : Region 513 0 5000000000 5300000000 :=
  (Region.join (region checkRow207) (region checkRow208))

theorem slab4 : Region 19 0 5000000000 5300000000 :=
  (Region.extend band19 (Region.extend band20 (Region.extend band21 (Region.extend band22 (Region.extend band23 (Region.extend band24 band25))))))

theorem band26 : Region 19 27 5300000000 8470000000 :=
  (Region.join
    (Region.join
    (Region.join (region checkRow209) (region checkRow210))
    (Region.join (region checkRow211) (region checkRow212)))
    (Region.join
    (Region.join (region checkRow213) (region checkRow214))
    (Region.join (region checkRow215)
    (Region.join (region checkRow216) (region checkRow217)))))

theorem band27 : Region 28 57 5300000000 8470000000 :=
  (Region.join
    (Region.join
    (Region.join (region checkRow218) (region checkRow219))
    (Region.join (region checkRow220) (region checkRow221)))
    (Region.join
    (Region.join (region checkRow222) (region checkRow223))
    (Region.join (region checkRow224) (region checkRow225))))

theorem band28 : Region 58 150 5300000000 8470000000 :=
  (Region.join
    (Region.join (region checkRow226) (region checkRow227))
    (Region.join (region checkRow228)
    (Region.join (region checkRow229) (region checkRow230))))

theorem band29 : Region 151 0 5300000000 8470000000 :=
  (Region.join
    (Region.join (region checkRow231)
    (Region.join (region checkRow232) (region checkRow233)))
    (Region.join (region checkRow234)
    (Region.join (region checkRow235) (region checkRow236))))

theorem slab5 : Region 19 0 5300000000 8470000000 :=
  (Region.extend band26 (Region.extend band27 (Region.extend band28 band29)))

theorem full_region : Region 19 0 1530000000 8470000000 :=
  (Region.join (Region.join slab1 slab2) (Region.join slab3 (Region.join slab4 slab5)))

theorem bound_all {n : ℕ} (hn : 19 ≤ n) : Bound n := full_region.bound hn

end Zolotarev.Projection
