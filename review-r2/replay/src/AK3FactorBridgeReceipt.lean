import AK3FactorBridgeReceiptKey
import AK3FactorBridgeIdCert

namespace AK3.FactorBridge
open AK3.FactorWitness
set_option maxRecDepth 26000
set_option maxHeartbeats 10000000

abbrev Trial (α : Type) := List Nat → Option (α × List Nat)
def tpure (a : α) : Trial α := fun s => some (a,s)
def tbind (p : Trial α) (q : α → Trial β) : Trial β := fun s =>
  match p s with
  | none => none
  | some (a,rest) => q a rest

instance : Monad Trial where
  pure := tpure
  bind := tbind

def Follows (p : Trial α) (x : α) : Prop :=
  ∀ a s rest, p s = some (a,rest) → a = x

theorem follow_pure (x : α) : Follows (pure x : Trial α) x := by
  intro a s rest h
  change some (x,s) = some (a,rest) at h
  exact (Prod.mk.inj (Option.some.inj h)).1.symm

theorem follow_bind {p : Trial α} {q : α → Trial β} {x : α} {y : β}
    (hp : Follows p x) (hq : Follows (q x) y) :
    Follows (p >>= q) y := by
  intro a s rest h
  change (match p s with | none => none | some (v,r) => q v r) = some (a,rest) at h
  cases hs : p s with
  | none => simp [hs] at h
  | some pr =>
    rcases pr with ⟨v,r⟩
    have hv := hp v s r hs
    rw [hs,hv] at h
    exact hq a r rest h

abbrev ReverseAll := ∀ i, 60 ≤ i → i < nodeBound → reverseCheck i = true

def takeLookup (k a b c : Nat) : Trial Nat
  | [] => none
  | i::rest =>
    if a < 4096 ∧ b < 4096 ∧ c < 4096 ∧ 60 ≤ i ∧ i < nodeBound ∧
        signature i = idKey k a b c
    then some (i,rest) else none

theorem follow_lookup (rev : ReverseAll) (k a b c : Nat) :
    Follows (takeLookup k a b c) (lookup k a b c) := by
  intro z s rs h
  cases s with
  | nil => simp [takeLookup] at h
  | cons i s =>
    simp only [takeLookup] at h
    split at h
    next ok =>
      have hi : i = z := (Prod.mk.inj (Option.some.inj h)).1
      exact hi.symm.trans (receipt_lookup_exact k a b c i ok.1 ok.2.1 ok.2.2.1
        ok.2.2.2.2.2 (rev i ok.2.2.2.1 ok.2.2.2.2.1)).symm
    next => simp at h

def withMul (O : Ops Code) (a b : Nat) : Trial Nat :=
  if a=0 then pure b else if b=0 then pure a else
  if a<60 ∧ b<60 then pure (O.mul (code a) (code b)).val else takeLookup 0 a b 0

def withInv (O : Ops Code) (a : Nat) : Trial Nat :=
  if a<60 then pure (O.inv (code a)).val else takeLookup 1 a 0 0

def takeMul (a b : Nat) := withMul codeOps a b
def takeInv (a : Nat) := withInv codeOps a

def takeConj (a b : Nat) : Trial Nat := do
  let m ← takeMul a b
  let z ← takeInv a
  takeMul m z

private theorem follow_with_mul (rev : ReverseAll) (O : Ops Code) (hO : O = codeOps) (a b : Nat) :
    Follows (withMul O a b) (idMul a b) := by
  subst O
  unfold withMul idMul
  split_ifs <;> first | apply follow_pure | apply follow_lookup rev

theorem follow_mul (rev : ReverseAll) (a b : Nat) :
    Follows (takeMul a b) (idMul a b) :=
  follow_with_mul rev codeOps rfl a b

private theorem follow_with_inv (rev : ReverseAll) (O : Ops Code) (hO : O = codeOps) (a : Nat) :
    Follows (withInv O a) (idInv a) := by
  subst O
  unfold withInv idInv
  split_ifs <;> first | apply follow_pure | apply follow_lookup rev

theorem follow_inv (rev : ReverseAll) (a : Nat) :
    Follows (takeInv a) (idInv a) :=
  follow_with_inv rev codeOps rfl a

theorem follow_conj (rev : ReverseAll) (a b : Nat) :
    Follows (takeConj a b) (idConj a b) := by
  unfold takeConj idConj
  apply follow_bind (follow_mul rev a b)
  apply follow_bind (follow_inv rev a)
  apply follow_mul rev

def withQ (O : Ops Code) (i : Nat) : Trial Nat :=
  let a := (tuple i 0).val
  let b := (tuple i 1).val
  let c := (tuple i 5).val
  let t := (readW O (tuple i) tWord).val
  if t=0 then pure 0 else if b≠0 then takeLookup 3 b t 0 else
  if a=0 ∧ c=0 then pure t else takeLookup 2 a c t

def takeQ (i : Nat) := withQ codeOps i

private theorem follow_with_q (rev : ReverseAll) (O : Ops Code) (hO : O = codeOps) (i : Nat) :
    Follows (withQ O i) (idQ i) := by
  subst O
  unfold withQ idQ
  dsimp only
  split_ifs <;> first | apply follow_pure | apply follow_lookup rev

theorem follow_q (rev : ReverseAll) (i : Nat) : Follows (takeQ i) (idQ i) :=
  follow_with_q rev codeOps rfl i

def takeAtom (v : Array Nat) (k j : Nat) : Trial Nat :=
  if k=0 then takeQ j else if k=1 then pure (v[j]?.getD badId) else pure 0

theorem follow_atom (rev : ReverseAll) (v : Array Nat) (k j : Nat) :
    Follows (takeAtom v k j) (idAtom v k j) := by
  unfold takeAtom idAtom
  split_ifs <;> first | apply follow_pure | apply follow_q rev

def takeProduct (v : Array Nat) : List Term → Nat → Trial Nat
  | [],d => pure d
  | (g,k,j)::xs,d => do
    let a ← takeAtom v k j
    let b ← takeInv a
    let c ← takeConj g b
    let d' ← takeMul d c
    takeProduct v xs d'

theorem follow_product (rev : ReverseAll) (v : Array Nat) (xs : List Term) (d : Nat) :
    Follows (takeProduct v xs d)
      (xs.foldl (fun e (g,k,j) => idMul e (idConj g (idInv (idAtom v k j)))) d) := by
  induction xs generalizing d with
  | nil => exact follow_pure d
  | cons q qs ih =>
    rcases q with ⟨g,k,j⟩
    simp only [takeProduct,List.foldl_cons]
    apply follow_bind (follow_atom rev v k j)
    apply follow_bind (follow_inv rev (idAtom v k j))
    apply follow_bind (follow_conj rev g _)
    apply follow_bind (follow_mul rev d _)
    apply ih

def takeLeft (v : Array Nat) (r : Route) (b : Nat) : Trial Nat :=
  if r.cross=8 then pure 0 else do
    let p ← takeProduct v (pre r) 0
    let a ← takeMul r.edge p
    let z ← takeMul a (mid r).1
    takeMul b z

theorem follow_left (rev : ReverseAll) (v : Array Nat) (r : Route) (b : Nat) :
    Follows (takeLeft v r b)
      (if r.cross=8 then 0 else idMul b (idMul (idMul r.edge (idProduct v (pre r))) (mid r).1)) := by
  unfold takeLeft
  split_ifs
  · apply follow_pure
  · apply follow_bind (follow_product rev v (pre r) 0)
    apply follow_bind (follow_mul rev r.edge _)
    apply follow_bind (follow_mul rev _ (mid r).1)
    apply follow_mul rev

def takeRow (v : Array Nat) (r : Route) : Trial (Nat × Nat) := do
  let a ← takeProduct v r.left 0
  let b ← takeProduct v r.right 0
  let nr ← takeInv r.edge
  let na ← takeInv a
  let p ← takeMul r.edge b
  let q ← takeMul p nr
  let B ← takeMul q na
  let nb ← takeInv B
  let c ← takeLeft v r nb
  let nc ← takeInv c
  let cr ← takeMul nc nb
  let Q ← takeQ r.here
  let out ← takeMul cr Q
  pure (c,out)

theorem follow_row (rev : ReverseAll) (v : Array Nat) (r : Route) :
    Follows (takeRow v r) (idRow v r) := by
  unfold takeRow idRow
  apply follow_bind (follow_product rev v r.left 0)
  apply follow_bind (follow_product rev v r.right 0)
  apply follow_bind (follow_inv rev r.edge)
  apply follow_bind (follow_inv rev _)
  apply follow_bind (follow_mul rev r.edge _)
  apply follow_bind (follow_mul rev _ _)
  apply follow_bind (follow_mul rev _ _)
  apply follow_bind (follow_inv rev _)
  apply follow_bind (follow_left rev v r _)
  apply follow_bind (follow_inv rev _)
  apply follow_bind (follow_mul rev _ _)
  apply follow_bind (follow_q rev _)
  apply follow_bind (follow_mul rev _ _)
  apply follow_pure

#print axioms follow_row
end AK3.FactorBridge
