import AK3NormalizeNodes
import AK3IterationReuse

namespace AK3.LabelReplay.Grounding
open AK3.LabelReplay

def endPrefix {G : Type*} [Group G] (f : G →* G) (X : G) : Nat → G
  | 0 => 1
  | n+1 => X * f (endPrefix f X n)

theorem endPrefix_append {G : Type*} [Group G] (f : G →* G) (X : G) (n : Nat) :
    endPrefix f X (n+1) = endPrefix f X n * iter f n X := by
  induction n with
  | zero => simp [endPrefix,iter]
  | succ n ih =>
    change X * f (endPrefix f X (n+1)) = (X * f (endPrefix f X n)) * f (iter f n X)
    rw [ih,map_mul,mul_assoc]

def edgeE : List Atom := [.letter (-6),.letter 5]
def edgeR : List Atom := [.letter (-6),.letter (-5),.letter (-4),.letter (-3),.letter (-2),
                         .letter 1,.letter 2,.letter 3,.letter 4,.letter 5]

end AK3.LabelReplay.Grounding
