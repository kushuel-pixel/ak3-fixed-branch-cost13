import AK3FactorBridgeIds

namespace AK3.FactorBridge
set_option maxRecDepth 25000
set_option maxHeartbeats 10000000

def restoreKey (s : Nat) : Nat :=
  lookup (s/4096^3) (s%4096) ((s/4096)%4096) ((s/4096^2)%4096)

def reverseCheck (i : Nat) : Bool := restoreKey (signature i) == i

def revSlice (j : Nat) : Bool :=
  (List.range' (60+55*j) 55).all fun i => if i < nodeBound then reverseCheck i else true

theorem restore_idKey (k a b c : Nat) (ha : a < 4096) (hb : b < 4096) (hc : c < 4096) :
    restoreKey (idKey k a b c) = lookup k a b c := by
  unfold restoreKey idKey
  congr 1 <;> omega

/-- On success the supplied number has the exact requested signature, and
the already-checked reverse table ensures it is the original lookup result. -/
theorem receipt_lookup_exact (k a b c i : Nat)
    (ha : a < 4096) (hb : b < 4096) (hc : c < 4096)
    (hs : signature i = idKey k a b c) (hv : reverseCheck i = true) :
    lookup k a b c = i := by
  rw [← restore_idKey k a b c ha hb hc,← hs]
  exact beq_iff_eq.mp hv

#print axioms receipt_lookup_exact
end AK3.FactorBridge
