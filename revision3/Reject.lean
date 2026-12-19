import Window.Records
namespace Heat.Schedule
open Subthree.Numeric
def sample := records.head?
def damaged : Bool := match sample, Proof.upgraded.head?, Scalar.inputs.head? with
  | some r, some b, some z =>
    let x := z.left b
    let y := z.right b
    let bad := fun f => {r with tests := r.tests.map f}
    let change := fun (f : Budget → Budget) => bad fun (t,bs) => (t,bs.map f)
    r.ok x y && !(r.ok {x with D := num 2} y) &&
      !({r with red := 0}.ok x y) && !({r with gain := num 2}.ok x y) &&
      !({r with tests := r.tests.drop 1}.ok x y) &&
      !((change fun p => {p with left := []}).ok x y) &&
      !((change fun p => {p with right := [1000]}).ok x y) &&
      !((change fun p => {p with dep := num 1}).ok x y) &&
      !((change fun p => {p with P := num 1}).ok x y)
  | _,_,_ => false
example : damaged = true := by native_decide
end Heat.Schedule
