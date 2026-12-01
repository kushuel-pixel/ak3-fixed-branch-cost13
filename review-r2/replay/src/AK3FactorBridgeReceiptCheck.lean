import AK3FactorBridgeReceipt
import AK3FactorBridgeReceiptData

namespace AK3.FactorBridge
set_option maxRecDepth 45000
set_option maxHeartbeats 12000000

def routeAt (k j : Nat) : Route := route ((cycleRows[k]?.getD [])[j]?.getD badId)
def archivedAt (k j : Nat) : Nat × Nat :=
  let (_,rs,v) := oldCode k
  let (a,b) := rs[j]?.getD (badId,badId)
  (v[a]?.getD badId,v[b]?.getD badId)

def checkReceipt (k j : Nat) (p : List Nat) : Bool :=
  takeRow lowIds (routeAt k j) p == some (archivedAt k j,[])

theorem receipt_result (rev : ReverseAll) (k j : Nat) (p : List Nat)
    (hp : checkReceipt k j p = true) :
    idRow lowIds (routeAt k j) = archivedAt k j :=
  (follow_row rev lowIds (routeAt k j) _ p [] (beq_iff_eq.mp hp)).symm

#print axioms receipt_result
end AK3.FactorBridge
