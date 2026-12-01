import AK3FactorBridgeReceiptCheck

namespace AK3.FactorBridge
set_option maxRecDepth 28000
set_option maxHeartbeats 8000000

def takeOldGate (v : Array Nat) : Gate4 → Trial Nat
  | (k,a,b,c) =>
    if k=0 then takeMul (v[a]?.getD badId) (v[b]?.getD badId)
    else if k=1 then takeInv (v[a]?.getD badId)
    else if k=2 then takeLookup 2 a b c
    else if k=3 then takeLookup 3 a b 0
    else pure a

theorem follow_old_gate (rev : ReverseAll) (v : Array Nat) (g : Gate4) :
    Follows (takeOldGate v g) (oldIdValue v g) := by
  rcases g with ⟨k,a,b,c⟩
  unfold takeOldGate oldIdValue
  dsimp only
  split_ifs <;> first | apply follow_mul rev | apply follow_inv rev | apply follow_lookup rev | apply follow_pure

def gatePrecedes (i : Nat) (g : Gate4) : Prop :=
  if g.1=0 then g.2.1 < i ∧ g.2.2.1 < i
  else if g.1=1 then g.2.1 < i else True

instance (i : Nat) (g : Gate4) : Decidable (gatePrecedes i g) := by unfold gatePrecedes; infer_instance

def gateTest (gs : List Gate4) (v : Array Nat) (i : Nat) : Bool :=
  match gs[i]? with
  | none => true
  | some g =>
    let id := v[i]?.getD badId
    decide (gatePrecedes i g) &&
      ((takeOldGate v g [id]).map Prod.fst == some id)

def testOld (k i : Nat) : Bool :=
  gateTest (oldCode k).1 (oldCode k).2.2 i

def testOldSlice (k j : Nat) : Bool := (List.range' (45*j) 45).all (testOld k)

def savedGate (v : Array Nat) (i : Nat) (g : Gate4) : Prop :=
    gatePrecedes i g ∧ v[i]?.getD badId = oldIdValue v g

theorem gateTest_sound (rev : ReverseAll) (gs : List Gate4) (v : Array Nat) (i : Nat)
    (g : Gate4) (h : gs[i]? = some g) (ok : gateTest gs v i = true) :
    savedGate v i g := by
  let id := v[i]?.getD badId
  have ht : (decide (gatePrecedes i g) && ((takeOldGate v g [id]).map Prod.fst == some id)) = true := by
    unfold gateTest at ok
    dsimp only at ok
    rwa [h] at ok
  simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ht
  refine ⟨ht.1,?_⟩
  cases he : takeOldGate v g [id] with
  | none => rw [he] at ht; simp at ht
  | some pair =>
    rcases pair with ⟨x,rest⟩
    have hh := follow_old_gate rev v g x [id] rest he
    have hx := ht.2
    rw [he] at hx
    have e : x = id := Option.some.inj hx
    exact e.symm.trans hh

theorem testOld_sound (rev : ReverseAll) (k i : Nat) (g : Gate4)
    (h : (oldCode k).1[i]? = some g) (ok : testOld k i = true) :
    savedGate (oldCode k).2.2 i g :=
  gateTest_sound rev (oldCode k).1 (oldCode k).2.2 i g h ok

#print axioms testOld_sound
end AK3.FactorBridge
