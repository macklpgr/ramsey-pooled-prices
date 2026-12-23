import Subthree.Listed

/-! Two-column prices obtained by moving a checked record. An entry stores the
number of its record, the span, and the logarithms used to price it. The text
is untrusted: every field is tested again before use. -/
namespace Move

structure Entry where
  base : ℕ
  span : Subthree.Grid.Span
  red : ℕ × ℕ × ℕ
  blue : ℕ × ℕ × ℕ

def nums (s : String) := (s.splitOn " ").map fun n => n.toNat?.getD 0

/-- Unused support prices, set above every admissible value. -/
def roof : ℕ := 100000000000000

def entry (s : String) : Entry :=
  match nums s with
  | [k,d,w,u,p,q,a,c,p',q',a',c',x,l,h,y,m,n] =>
      ⟨k,⟨d,⟨w,u⟩,⟨p,q,⟨a,roof,c,roof⟩⟩,⟨p',q',⟨a',roof,c',roof⟩⟩⟩,⟨x,l,h⟩,⟨y,m,n⟩⟩
  | _ => ⟨0,⟨0,⟨0,0⟩,⟨0,0,⟨0,0,0,0⟩⟩,⟨0,0,⟨0,0,0,0⟩⟩⟩,⟨0,0,0⟩,⟨0,0,0⟩⟩

end Move
