import AK3FactorBridgeConcrete
import AK3FactorBridgeRouteData

namespace AK3.FactorBridge
open AK3.FactorWitness
open AK3.LabelReplay AK3.LabelReplay.Grounding
set_option maxRecDepth 28000
set_option maxHeartbeats 18000000

def tuple (i : Nat) (j : Fin 8) : Code :=
  code (((bridgeTuples[i/60]?.getD #[])[i%60]?.getD #[])[j.val]?.getD 0)

def route (i : Nat) : Route :=
  ((bridgeRoutes[i/10]?.getD #[])[i%10]?.getD ⟨0,0,8,[],[]⟩)

def equalAssign (a b : Fin 8 → Code) : Bool :=
  (List.finRange 8).all fun j => a j == b j

theorem equalAssign_sound {a b : Fin 8 → Code} (h : equalAssign a b = true) : a = b := by
  funext i
  exact beq_iff_eq.mp (List.all_eq_true.mp h i (List.mem_finRange i))

def erasesPowers (a : Fin 8 → Code) : Bool :=
  readW codeOps a M == code 0 && readW codeOps a N == code 0

def erasesLast (a : Fin 8 → Code) : Bool :=
  codeOps.mul (readW codeOps a dWord) (readW codeOps a fWord) == code 0

def pairList (xs : List Nat) : List (Nat × Nat) :=
  xs.zip (xs.drop 1 ++ xs.take 1)

def listedCycleEdges := cycleRows.flatMap pairList

def checkGuard (i : Nat) (low : Bool) (x y k j : Nat)
    (a : Fin 8 → Code) : Bool :=
  if k=0 then equalAssign a (tuple j) && erasesPowers a && erasesLast a
  else if k=1 then decide (j < i) && ((route j).cross==8) && equalAssign a (tuple (route j).here)
  else if k=2 then equalAssign a (tuple x)
  else if k=3 then !low && equalAssign a (tuple y)
  else false

-- k=0 means a known target read, k=1 means a smaller solved low row,
-- k=2 denotes the unknown at the current phase, k=3 the unknown at its successor.
def inspectTerms (i : Nat) (low real : Bool) (x y depth : Nat) :
    Nat → (Fin 8 → Code) → Code → List (Nat × Nat × Nat) → Bool
  | n,_,_,[] => n == 8
  | n,a,g,(p,k,j)::xs =>
    let category := if real then
        if n=depth then k==3 else decide (k < 2)
      else if n=0 then k==2 else decide (k < 2)
    (g == code p) && category && checkGuard i low x y k j a &&
      inspectTerms i low real x y depth (n+1) (shift codeOps a)
        (codeOps.mul g (readW codeOps a rWord)) xs

def inspectRow (i next : Nat) : Bool :=
  let rs := route i
  let a := tuple rs.here
  erasesPowers a && (readW codeOps a rWord == code rs.edge) &&
    inspectTerms i (rs.cross==8) false rs.here (route next).here rs.cross 0 a (code 0) rs.left &&
    inspectTerms i (rs.cross==8) true rs.here (route next).here rs.cross 0 (realShift codeOps a) (code 0) rs.right

def inspectLow (i : Nat) : Bool :=
  if (route i).cross==8 then inspectRow i i else true

def inspectSlice (lo n : Nat) : Bool :=
  (List.range' lo n).all inspectLow

def inspectCycle (k : Nat) : Bool :=
  (pairList (cycleRows[k]?.getD [])).all fun (i,next) => inspectRow i next

end AK3.FactorBridge
