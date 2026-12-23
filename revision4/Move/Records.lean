import Move.Records0
import Move.Records1
import Move.Records2
import Move.Records3
import Move.Records4
import Move.Records5
import Move.Records6
import Move.Records7

namespace Move

def records := records0 ++ records1 ++ records2 ++ records3 ++ records4 ++ records5 ++ records6 ++ records7

theorem checked : records.all Base.ok = true := by
  simp only [records,List.all_append,Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨checked0,checked1⟩,checked2⟩,checked3⟩,checked4⟩,checked5⟩,checked6⟩,checked7⟩

end Move
