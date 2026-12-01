import AK3FactorBridgeRouteCheck
import AK3FactorWitnessTable
namespace AK3.FactorBridge
open AK3.FactorWitness
def splitQ (i : Nat) : Bool :=
  let a := (tuple i 0).val
  let b := (tuple i 1).val
  let c := (tuple i 5).val
  let t := (readW codeOps (tuple i) tWord).val
  t == 0 || b == 0 || (a == 0 && c == 0)

end AK3.FactorBridge
