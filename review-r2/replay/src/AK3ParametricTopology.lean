import AK3ParametricWordCore

namespace AK3.ParametricTopology

abbrev Graph := List (Nat × Nat)

def follow (g : Graph) (v : Nat) : List Nat → Option Nat
  | [] => some v
  | i::p => match g[i]? with
    | none => none
    | some (a,b) => if v=a then follow g b p else none

theorem follow_append (g : Graph) (v : Nat) (p q : List Nat) :
    follow g v (p++q) = (follow g v p).bind (fun w => follow g w q) := by
  induction p generalizing v with
  | nil => rfl
  | cons i p ih =>
    simp only [List.cons_append,follow]
    split
    · rfl
    · split
      · exact ih _
      · rfl

def copies (w : List Nat) : Nat → List Nat
  | 0 => []
  | n+1 => w ++ copies w n

theorem cycle (g : Graph) (c : List Nat) (v : Nat) (h : follow g v c = some v) (t : Nat) :
    follow g v (copies c t) = some v := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [copies,follow_append,h,Option.bind_some,ih]

theorem repeatRoute (g : Graph) (a v b : Nat) (p c q : List Nat)
    (front : follow g a p = some v) (loop : follow g v c = some v)
    (tail : follow g v q = some b) (t : Nat) :
    follow g a (p ++ copies c t ++ q) = some b := by
  simp only [follow_append,front,Option.bind_some,cycle g c v loop,tail]

end AK3.ParametricTopology
