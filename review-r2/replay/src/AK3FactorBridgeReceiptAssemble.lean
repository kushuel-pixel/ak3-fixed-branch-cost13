import AK3FactorBridgeReceiptPieces
namespace AK3.FactorBridge
set_option maxRecDepth 30000
set_option maxHeartbeats 10000000

theorem newRoots_at (k j : Nat) (h : j < (cycleRows[k]?.getD []).length) :
    (newRoots k)[j]? = some (idRow lowIds (routeAt k j)) := by
  simp only [newRoots,routeAt,List.getElem?_map,List.getElem?_eq_getElem h,Option.getD_some,Option.map_some]

theorem archiveRoots_at (k j : Nat) (h : j < (oldCode k).2.1.length) :
    (archivedRoots k)[j]? = some (archivedAt k j) := by
  unfold archivedRoots archivedAt
  dsimp only
  simp only [List.getElem?_map,List.getElem?_eq_getElem h,Option.getD_some,Option.map_some]

theorem matching_roots (k n : Nat)
    (hn : (cycleRows[k]?.getD []).length = n)
    (ho : (oldCode k).2.1.length = n)
    (all : ∀ j < n, idRow lowIds (routeAt k j) = archivedAt k j) :
    newRoots k = archivedRoots k := by
  apply List.ext_getElem?
  intro j
  by_cases h : j < n
  · rw [newRoots_at k j (by rw [hn]; exact h),archiveRoots_at k j (by rw [ho]; exact h), all j h]
  · have ha : (newRoots k).length ≤ j := by simpa only [newRoots,List.length_map,hn] using (Nat.le_of_not_gt h)
    have hb : (archivedRoots k).length ≤ j := by simpa only [archivedRoots,List.length_map,ho] using (Nat.le_of_not_gt h)
    rw [List.getElem?_eq_none ha,List.getElem?_eq_none hb]

#print axioms matching_roots
end AK3.FactorBridge
