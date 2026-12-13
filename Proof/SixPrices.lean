module

public import Proof.SixPrice0
public import Proof.SixPrice1
public import Proof.SixPrice2
public import Proof.SixPrice3
public import Proof.SixPrice4
public import Proof.SmallPrices

@[expose] public section

namespace Zolotarev.Six
open Zolotarev.Small

theorem prices : Prices 3 := by
  have h := first_row ticket0 (by decide)
  have h := append_row h ticket1 (by decide)
  have h := append_row h ticket2 (by decide)
  have h := append_row h ticket3 (by decide)
  have h := append_row h ticket4 (by decide)
  have h := append_row h ticket5 (by decide)
  have h := append_row h ticket6 (by decide)
  have h := append_row h ticket7 (by decide)
  have h := append_row h ticket8 (by decide)
  have h := append_row h ticket9 (by decide)
  have h := append_row h ticket10 (by decide)
  have h := append_row h ticket11 (by decide)
  have h := append_row h ticket12 (by decide)
  have h := append_row h ticket13 (by decide)
  have h := append_row h ticket14 (by decide)
  have h := append_row h ticket15 (by decide)
  have h := append_row h ticket16 (by decide)
  have h := append_row h ticket17 (by decide)
  have h := append_row h ticket18 (by decide)
  have h := append_row h ticket19 (by decide)
  have h := append_row h ticket20 (by decide)
  have h := append_row h ticket21 (by decide)
  have h := append_row h ticket22 (by decide)
  have h := append_row h ticket23 (by decide)
  have h := append_row h ticket24 (by decide)
  have h := append_row h ticket25 (by decide)
  have h := append_row h ticket26 (by decide)
  have h := append_row h ticket27 (by decide)
  have h := append_row h ticket28 (by decide)
  have h := append_row h ticket29 (by decide)
  have h := append_row h ticket30 (by decide)
  have h := append_row h ticket31 (by decide)
  have h := append_row h ticket32 (by decide)
  have h := append_row h ticket33 (by decide)
  have h := append_row h ticket34 (by decide)
  have h := append_row h ticket35 (by decide)
  have h := append_row h ticket36 (by decide)
  have h := append_row h ticket37 (by decide)
  have h := append_row h ticket38 (by decide)
  have h := append_row h ticket39 (by decide)
  have h := append_row h ticket40 (by decide)
  have h := append_row h ticket41 (by decide)
  have h := append_row h ticket42 (by decide)
  have h := append_row h ticket43 (by decide)
  have h := append_row h ticket44 (by decide)
  have h := append_row h ticket45 (by decide)
  have h := append_row h ticket46 (by decide)
  have h := append_row h ticket47 (by decide)
  have h := append_row h ticket48 (by decide)
  exact finish h

end Zolotarev.Six
