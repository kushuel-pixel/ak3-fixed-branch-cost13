import AK3FactorLowerPlanSixData
import AK3FactorLowerCycle
import AK3FactorPackedSound

namespace AK3.FactorLower
open AK3.FactorWitness
set_option maxRecDepth 24000
set_option maxHeartbeats 12000000

def conjugateCode (g t : Code) : Code :=
  packedOps.mul (packedOps.mul g t) (packedOps.inv g)

def twoPower (g : Code) (n : Nat) : Code :=
  n.rec packedOps.one (fun _ v => packedOps.mul v g)

def planValue (skeleton : List Int) (power2 s : Nat) : Nat × Nat × Nat × Nat → Code
  | (k,i,j,t) =>
    if k = 0 then packedOps.mul (code (slot s i)) (code (slot s j))
    else if k = 1 then packedOps.inv (code (slot s i))
    else if k = 2 then
      conjugateCode (readW packedOps (fun z => if z.val = 0 then code i else if z.val = 5 then code j else code 0) skeleton) (code t)
    else if k = 3 then conjugateCode (twoPower (code i) power2) (code j)
    else code i

def runPlan (skeleton : List Int) (power2 : Nat) :
    Nat → Nat → List (Nat × Nat × Nat × Nat) → Nat
  | _, s, [] => s
  | i, s, g :: gs => runPlan skeleton power2 (i+1) (addSlot s i (planValue skeleton power2 s g).val) gs

def planPairs (skeleton : List Int) (power2 : Nat) : List (Code × Code) :=
  let s := runPlan skeleton power2 0 0 planSix
  planSixRoots.map fun (i,j) => (code (slot s i), code (slot s j))

def products (ps : List (Code × Code)) : Code × Code :=
  (ps.foldl (fun a p => packedOps.mul a p.1) packedOps.one,
    ps.foldl (fun a p => packedOps.mul p.2 a) packedOps.one)

def survivingSkeleton : List Int := [-1,-1,6,1,-6,1,1,6,6,-1]

theorem plan_six_products : products (planPairs survivingSkeleton 4) = (code 0,code 8) := by
  decide +kernel

private theorem decode_pack_mul (a b : Code) :
    decode (packedOps.mul a b) = decode a * decode b := by
  rw [packed_ops_eq,decode_mul]

private theorem decode_pack_one : decode packedOps.one = 1 := by
  rw [packed_ops_eq,decode_one]

def decodedPairs (ps : List (Code × Code)) : List (Perm5 × Perm5) :=
  ps.map fun p => (decode p.1,decode p.2)

private theorem left_fold (ps : List (Code × Code)) (a : Code) :
    decode (ps.foldl (fun v p => packedOps.mul v p.1) a) =
      decode a * leftTotal (decodedPairs ps) := by
  induction ps generalizing a with
  | nil => simp [decodedPairs,leftTotal]
  | cons p ps ih =>
    simp only [List.foldl_cons,ih,decode_pack_mul,decodedPairs,leftTotal,List.map_cons,List.prod_cons]
    exact mul_assoc _ _ _

private theorem right_fold (ps : List (Code × Code)) (a : Code) :
    decode (ps.foldl (fun v p => packedOps.mul p.2 v) a) =
      rightTotal (decodedPairs ps) * decode a := by
  induction ps generalizing a with
  | nil => simp [decodedPairs,rightTotal]
  | cons p ps ih =>
    simp only [List.foldl_cons,ih,decode_pack_mul,decodedPairs,rightTotal,List.map_cons,List.reverse_cons,List.map_append,List.prod_append,List.prod_cons]
    exact (mul_assoc _ _ _).symm

theorem no_return_plan_six (x : Perm5) :
    ¬ Returns (decodedPairs (planPairs survivingSkeleton 4)) x x := by
  apply no_return_of_products
  · have h := congrArg (fun p : Code × Code => decode p.1) plan_six_products
    simpa only [products,left_fold,decode_pack_one,one_mul,← show codeOps.one = code 0 from rfl,decode_one] using h
  · have h := congrArg (fun p : Code × Code => decode p.2) plan_six_products
    have h' : rightTotal (decodedPairs (planPairs survivingSkeleton 4)) = decode (code 8) := by
      simpa only [products,right_fold,decode_pack_one,mul_one] using h
    rw [h']
    intro hz
    have he := congrArg (fun z : Perm5 => z (1 : Fin 5)) hz
    exact (show ¬ (decode (code 8)) (1 : Fin 5) = 1 by decide +kernel) he

#print axioms plan_six_products
#print axioms no_return_plan_six
end AK3.FactorLower
