import Move.Entries

namespace Heat.Proof

def upgraded : List Subthree.Grid.Span := Move.entries.map Move.Entry.span
def ordinary : List Subthree.Grid.Span := []
def newSpans := upgraded ++ ordinary

end Heat.Proof
