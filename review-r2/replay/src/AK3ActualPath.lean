import AK3LabelReplay
import AK3ParametricTopology

namespace AK3.LabelReplay
open AK3.ParametricWord (rep)
open AK3.ParametricTopology (copies)

def read (labels : List (List Atom)) (p : List Nat) : List Atom :=
  p.flatMap (fun e => labels.getD e [])

theorem read_append (labels : List (List Atom)) (p q : List Nat) :
    read labels (p++q) = read labels p ++ read labels q := by
  exact List.flatMap_append

theorem read_copies (labels : List (List Atom)) (p : List Nat) (t k : Nat) :
    word t (read labels (copies p k)) = rep (word t (read labels p)) k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [copies,rep,read_append,word_append,ih]

theorem read_varying (labels : List (List Atom)) (pre loop tail : List Nat) (u : Nat) :
    word u (read labels (pre ++ copies loop (u+5) ++ tail)) =
      word u (read labels pre ++ [.power (read labels loop) 1 5] ++ read labels tail) := by
  simp only [read_append, word_append, read_copies]
  simp [word,value,List.append_assoc]

end AK3.LabelReplay
