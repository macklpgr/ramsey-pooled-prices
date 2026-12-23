import Heat.Book0
import Heat.Book1
import Heat.Book2
import Heat.Book3
import Heat.Book4
import Heat.Book5
import Heat.Book6
import Heat.Book7
import Heat.Book8
import Heat.Book9
import Heat.Book10
import Heat.Book11

namespace Heat.Proof
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def book := part0 ++ part1 ++ part2 ++ part3 ++ part4 ++ part5 ++ part6 ++ part7 ++ part8 ++ part9 ++ part10 ++ part11

theorem ordered : book.map Strip.i = List.range' 32 1568 := by
  simp only [book,List.map_append,order0,order1,order2,order3,order4,order5,order6,order7,order8,order9,order10,order11]
  decide +kernel

theorem validOffers : offers.all valid = true := by native_decide

theorem passed : book.all Strip.ok = true := by
  simp only [book,List.all_append,Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨passed0,passed1⟩,passed2⟩,passed3⟩,passed4⟩,passed5⟩,passed6⟩,passed7⟩,passed8⟩,passed9⟩,passed10⟩,passed11⟩

end Heat.Proof
