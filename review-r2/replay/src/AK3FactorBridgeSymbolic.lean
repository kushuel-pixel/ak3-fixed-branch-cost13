import AK3FactorBridgeEliminate
import AK3FactorShortlistCheck
import AK3FactorLowerPlanSixData

namespace AK3.FactorBridge
open AK3.FactorWitness AK3.LabelReplay.Grounding
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 12000000

/-- Leaves are exactly the two input-dependent operations of the old bytecode. -/
inductive Expr where
  | lit (c : Code)
  | skeleton (a b t : Code)
  | exponent (a t : Code)
  | mul (u v : Expr)
  | inv (u : Expr)
  deriving DecidableEq, Inhabited

def ez : Expr := .lit (code 0)
def emul : Expr → Expr → Expr
  | .lit a, b => if a.val=0 then b else
      match b with
      | .lit z => .lit (codeOps.mul a z)
      | b => .mul (.lit a) b
  | a, .lit b => if b.val=0 then a else .mul a (.lit b)
  | a,b => .mul a b

def einv : Expr → Expr
  | .lit a => .lit (codeOps.inv a)
  | a => .inv a

def econj (a b : Expr) : Expr := emul (emul a b) (einv a)

def qExpr (i : Nat) : Expr :=
  let a := tuple i 0; let b := tuple i 1; let c := tuple i 5
  let t := readW codeOps (tuple i) tWord
  if t.val = 0 then ez
  else if b.val ≠ 0 then .exponent b t
  else if a.val = 0 ∧ c.val = 0 then .lit t
  else .skeleton a c t

def knownExprAtom (v : Nat → Expr) (k j : Nat) : Expr :=
  if k=0 then qExpr j else if k=1 then v j else ez

def symProduct (v : Nat → Expr) (ts : List Term) : Expr :=
  ts.foldl (fun e (g,k,j) => emul e (econj (.lit (code g)) (einv (knownExprAtom v k j)))) ez

def symRow (v : Nat → Expr) (r : Route) : Expr × Expr :=
  let a := symProduct v r.left
  let b := symProduct v r.right
  let R := Expr.lit (code r.edge)
  let B := emul (emul (emul R b) (einv R)) (einv a)
  let cut := emul (emul R (symProduct v (pre r))) (.lit (code (mid r).1))
  let C := if r.cross=8 then ez else emul (einv B) cut
  (C, emul (emul (einv C) (einv B)) (qExpr r.here))

def symTable : Nat → (Nat → Expr)
  | 0 => fun _ => ez
  | n+1 => let old := symTable n
    Function.update old n (symRow old (route n)).2

def bridgeRoots (k : Nat) : List (Expr × Expr) :=
  (cycleRows[k]?.getD []).map fun i => symRow (symTable i) (route i)

def oldValue (vals : Array Expr) : Nat × Nat × Nat × Nat → Expr
  | (k,i,j,t) =>
    if k=0 then emul (vals[i]?.getD ez) (vals[j]?.getD ez)
    else if k=1 then einv (vals[i]?.getD ez)
    else if k=2 then .skeleton (code i) (code j) (code t)
    else if k=3 then .exponent (code i) (code j)
    else .lit (code i)

def oldTerms (gs : List (Nat × Nat × Nat × Nat)) (rs : List (Nat × Nat)) : List (Expr × Expr) :=
  let vals := gs.foldl (fun arr input => arr.push (oldValue arr input)) #[]
  rs.map fun (i,j) => (vals[i]?.getD ez,vals[j]?.getD ez)

def oldRoots : Nat → List (Expr × Expr)
  | 0 => oldTerms AK3.FactorLower.Shortlist.gates0 AK3.FactorLower.Shortlist.roots0
  | 1 => oldTerms AK3.FactorLower.Shortlist.gates1 AK3.FactorLower.Shortlist.roots1
  | 2 => oldTerms AK3.FactorLower.Shortlist.gates2 AK3.FactorLower.Shortlist.roots2
  | 3 => oldTerms AK3.FactorLower.Shortlist.gates3 AK3.FactorLower.Shortlist.roots3
  | 4 => oldTerms AK3.FactorLower.Shortlist.gates4 AK3.FactorLower.Shortlist.roots4
  | 5 => oldTerms AK3.FactorLower.planSix AK3.FactorLower.planSixRoots
  | _ => []

end
end AK3.FactorBridge
