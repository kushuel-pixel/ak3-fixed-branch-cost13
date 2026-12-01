import AK3FactorBridgeSymbolic
import AK3FactorBridgeIdData

namespace AK3.FactorBridge
open AK3.FactorWitness
set_option maxRecDepth 30000
set_option maxHeartbeats 12000000

abbrev badId : Nat := 8192

def idSlot (a : Array Nat) (width block i : Nat) : Nat :=
  ((a[i/block]?.getD 0) >>> (width*(i%block))) % 2^width

def idKey (k a b c : Nat) := a + 4096*b + 4096^2*c + 4096^3*k

def idHash (k a b c : Nat) := ((((k*9349+a)*9539+b)*7879+c)%16381)

def signature (i : Nat) : Nat := idSlot nodeSignatures 40 32 (i-60)

def idProbe (key : Nat) : Nat → Nat → Nat
  | 0,_ => badId
  | t+1,pos =>
    let u := idSlot lookupIds 12 64 pos
    if u < 60 ∨ nodeBound ≤ u then badId
    else if signature u = key then u
    else idProbe key t ((pos+1)%16381)

def lookup (k a b c : Nat) : Nat := idProbe (idKey k a b c) probingBound (idHash k a b c)

theorem probe_sound (key t pos : Nat) (ok : idProbe key t pos < nodeBound) :
    60 ≤ idProbe key t pos ∧ signature (idProbe key t pos) = key := by
  induction t generalizing pos with
  | zero =>
    have hz : ¬ badId < nodeBound := by decide
    exact (hz ok).elim
  | succ t ih =>
    let u := idSlot lookupIds 12 64 pos
    by_cases hb : u < 60 ∨ nodeBound ≤ u
    · have hh : idProbe key (t+1) pos = badId := by simp only [idProbe,u,hb,ite_true]
      rw [hh] at ok
      have hz : ¬ badId < nodeBound := by decide
      exact (hz ok).elim
    · by_cases he : signature u = key
      · have hh : idProbe key (t+1) pos = u := by simp only [idProbe,u,hb,he,ite_false,ite_true]
        rw [hh]
        exact ⟨by omega,he⟩
      · have hh : idProbe key (t+1) pos = idProbe key t ((pos+1)%16381) := by
          simp only [idProbe,u,hb,he,ite_false]
        rw [hh] at ok ⊢
        exact ih _ ok

theorem lookup_sound (k a b c : Nat) (ok : lookup k a b c < nodeBound) :
    60 ≤ lookup k a b c ∧ signature (lookup k a b c) = idKey k a b c :=
  probe_sound _ _ _ ok

def idMul (a b : Nat) : Nat :=
  if a = 0 then b else if b = 0 then a else
  if a < 60 ∧ b < 60 then (codeOps.mul (code a) (code b)).val else lookup 0 a b 0

def idInv (a : Nat) : Nat :=
  if a < 60 then (codeOps.inv (code a)).val else lookup 1 a 0 0

def idConj (a b : Nat) : Nat := idMul (idMul a b) (idInv a)

def idQ (i : Nat) : Nat :=
  let a := (tuple i 0).val
  let b := (tuple i 1).val
  let c := (tuple i 5).val
  let t := (readW codeOps (tuple i) tWord).val
  if t = 0 then 0 else if b ≠ 0 then lookup 3 b t 0 else
  if a = 0 ∧ c = 0 then t else lookup 2 a c t

def idAtom (v : Array Nat) (k j : Nat) : Nat :=
  if k=0 then idQ j else if k=1 then v[j]?.getD badId else 0

def idProduct (v : Array Nat) (xs : List Term) : Nat :=
  xs.foldl (fun d (g,k,j) => idMul d (idConj g (idInv (idAtom v k j)))) 0

def idRow (v : Array Nat) (r : Route) : Nat × Nat :=
  let a := idProduct v r.left
  let b := idProduct v r.right
  let R := r.edge
  let B := idMul (idMul (idMul R b) (idInv R)) (idInv a)
  let cut := idMul (idMul R (idProduct v (pre r))) (mid r).1
  let C := if r.cross=8 then 0 else idMul (idInv B) cut
  (C, idMul (idMul (idInv C) (idInv B)) (idQ r.here))

def idTable : Nat → Array Nat
  | 0 => #[]
  | n+1 => let old := idTable n
    old.push (if (route n).cross = 8 then (idRow old (route n)).2 else 0)

def bridgeIds (k : Nat) : List (Nat × Nat) :=
  let tbl := idTable bridgeRouteCount
  (cycleRows[k]?.getD []).map fun i => idRow tbl (route i)

def oldIdValue (vals : Array Nat) : Nat × Nat × Nat × Nat → Nat
  | (k,i,j,t) =>
    if k=0 then idMul (vals[i]?.getD badId) (vals[j]?.getD badId)
    else if k=1 then idInv (vals[i]?.getD badId)
    else if k=2 then lookup 2 i j t
    else if k=3 then lookup 3 i j 0
    else i

def oldIdTerms (gs : List (Nat × Nat × Nat × Nat)) (rs : List (Nat × Nat)) : List (Nat × Nat) :=
  let vals := gs.foldl (fun arr p => arr.push (oldIdValue arr p)) #[]
  rs.map fun (i,j) => (vals[i]?.getD badId,vals[j]?.getD badId)

def oldIds : Nat → List (Nat × Nat)
  | 0 => oldIdTerms AK3.FactorLower.Shortlist.gates0 AK3.FactorLower.Shortlist.roots0
  | 1 => oldIdTerms AK3.FactorLower.Shortlist.gates1 AK3.FactorLower.Shortlist.roots1
  | 2 => oldIdTerms AK3.FactorLower.Shortlist.gates2 AK3.FactorLower.Shortlist.roots2
  | 3 => oldIdTerms AK3.FactorLower.Shortlist.gates3 AK3.FactorLower.Shortlist.roots3
  | 4 => oldIdTerms AK3.FactorLower.Shortlist.gates4 AK3.FactorLower.Shortlist.roots4
  | 5 => oldIdTerms AK3.FactorLower.planSix AK3.FactorLower.planSixRoots
  | _ => []

def checkIds (k : Nat) : Bool :=
  let a := bridgeIds k
  (a == oldIds k) && a.all (fun (l,r) => decide (l < nodeBound ∧ r < nodeBound))

#print axioms lookup_sound
end AK3.FactorBridge
