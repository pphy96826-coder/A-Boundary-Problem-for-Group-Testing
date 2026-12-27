import Budget.WidthThreeRows.T80
import Budget.WidthThreeFast

namespace HHW.Budget.WidthThree.Rows
open Engine
set_option Elab.async false
set_option maxHeartbeats 20000000
set_option maxRecDepth 8192

/- Each stamp is proved directly, by restriction to an earlier stamp,
   or by checking every possible first query against that history. -/
theorem t80 : Stamp 3 0x70100069ccc00018140000b2a00005110000244800010340022d23001052180003ca80001e04001c733000058d0000082ae0071912 :=
  useFast 7 0x70100069ccc00018140000b2a00005110000244800010340022d23001052180003ca80001e04001c733000058d0000082ae0071912 0x1e0f44008141ca74652013cfa600651 0x808004000000000220100008000400010000000401001010000010000080000000001271 empty (by decide +kernel)

end HHW.Budget.WidthThree.Rows
