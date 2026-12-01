import AK3FactorBridgeIds
import AK3FactorBridgeIdCertData

namespace AK3.FactorBridge
open AK3.FactorWitness
set_option maxRecDepth 35000
set_option maxHeartbeats 12000000

def lowIdCheck (i : Nat) : Bool :=
  let r := route i
  let id := lowIds[i]?.getD badId
  if r.cross=8 then (id == (idRow lowIds r).2) && decide (id < nodeBound)
  else id == 0

def lowIdSlice (j : Nat) : Bool :=
  (List.range' (6*j) 6).all fun i => if i < bridgeRouteCount then lowIdCheck i else true

abbrev Gate4 := Nat × Nat × Nat × Nat

def oldCode : Nat → List Gate4 × List (Nat × Nat) × Array Nat
  | 0 => (AK3.FactorLower.Shortlist.gates0,AK3.FactorLower.Shortlist.roots0,oldIdCert0)
  | 1 => (AK3.FactorLower.Shortlist.gates1,AK3.FactorLower.Shortlist.roots1,oldIdCert1)
  | 2 => (AK3.FactorLower.Shortlist.gates2,AK3.FactorLower.Shortlist.roots2,oldIdCert2)
  | 3 => (AK3.FactorLower.Shortlist.gates3,AK3.FactorLower.Shortlist.roots3,oldIdCert3)
  | 4 => (AK3.FactorLower.Shortlist.gates4,AK3.FactorLower.Shortlist.roots4,oldIdCert4)
  | 5 => (AK3.FactorLower.planSix, AK3.FactorLower.planSixRoots, oldIdCert5)
  | _ => ([],[],#[])

def oldIdCheck (k i : Nat) : Bool :=
  let (gs,_,vs) := oldCode k
  match gs[i]? with
  | none => true
  | some t =>
    let id := vs[i]?.getD badId
    decide (id < nodeBound) && (id == oldIdValue vs t) &&
      if t.1 = 0 then decide (t.2.1 < i ∧ t.2.2.1 < i)
      else if t.1 = 1 then decide (t.2.1 < i) else true

def oldIdSlice (k j : Nat) : Bool :=
  (List.range' (70*j) 70).all (oldIdCheck k)

def newRoots (k : Nat) : List (Nat × Nat) :=
  (cycleRows[k]?.getD []).map fun i => idRow lowIds (route i)

def archivedRoots (k : Nat) : List (Nat × Nat) :=
  let (_,rs,vs) := oldCode k
  rs.map fun (a,b) => (vs[a]?.getD badId,vs[b]?.getD badId)

def rootIdSlice (k j : Nat) : Bool :=
  let a := ((newRoots k).drop (3*j)).take 3
  let b := ((archivedRoots k).drop (3*j)).take 3
  (a == b) && a.all (fun (l,r) => decide (l < nodeBound ∧ r < nodeBound))

theorem rootIdSlice_eq (k j : Nat) (h : rootIdSlice k j = true) :
    ((newRoots k).drop (3*j)).take 3 = ((archivedRoots k).drop (3*j)).take 3 := by
  simp only [rootIdSlice,Bool.and_eq_true,beq_iff_eq] at h
  exact h.1

end AK3.FactorBridge
