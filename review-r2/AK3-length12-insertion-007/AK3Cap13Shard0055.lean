import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix55 : List Int := [-6,-1,-1,6,-1,-1]
private def w55_0 : List Int := [-1,-6,-6,-6,1,1,-6,-1,-1,6,-1,-1]
private theorem k55_0 : ClosedSkeleton12 w55_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w55_1 : List Int := [6,6,-1,6,1,1,-6,-1,-1,6,-1,-1]
private theorem k55_1 : ClosedSkeleton12 w55_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w55_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w55_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w55_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w55_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w55_1 28 (by decide +kernel))
private def w55_2 : List Int := [-1,6,6,6,1,1,-6,-1,-1,6,-1,-1]
private theorem k55_2 : ClosedSkeleton12 w55_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w55_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w55_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w55_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w55_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w55_2 28 (by decide +kernel))
private def w55_3 : List Int := [6,-1,-1,-1,-6,1,-6,-1,-1,6,-1,-1]
private theorem k55_3 : ClosedSkeleton12 w55_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w55_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w55_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w55_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w55_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w55_3 28 (by decide +kernel))
private def w55_4 : List Int := [6,1,1,1,-6,1,-6,-1,-1,6,-1,-1]
private theorem k55_4 : ClosedSkeleton12 w55_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w55_5 : List Int := [-1,-6,1,-6,-6,1,-6,-1,-1,6,-1,-1]
private theorem k55_5 : ClosedSkeleton12 w55_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w55_6 : List Int := [-6,-1,-1,-1,6,1,-6,-1,-1,6,-1,-1]
private theorem k55_6 : ClosedSkeleton12 w55_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w55_7 : List Int := [-6,1,1,1,6,1,-6,-1,-1,6,-1,-1]
private theorem k55_7 : ClosedSkeleton12 w55_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w55_8 : List Int := [1,1,-6,1,6,1,-6,-1,-1,6,-1,-1]
private theorem k55_8 : ClosedSkeleton12 w55_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    right; left
    change testPairs (readPairs w55_8 4 gates3 roots3) links3 = false
    have hp : readPairs w55_8 4 gates3 roots3 = [(code 52,code 57),(code 49,code 42),(code 20,code 14),(code 45,code 12),(code 34,code 16),(code 46,code 48),(code 10,code 23),(code 9,code 18),(code 56,code 55),(code 20,code 3),(code 26,code 42),(code 32,code 34),(code 2,code 44),(code 29,code 16),(code 45,code 33),(code 56,code 27),(code 48,code 18),(code 50,code 26)] := by decide +kernel
    rw [hp] <;> decide +kernel
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w55_8 10 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (rejects_sound w55_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w55_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w55_8 28 (by decide +kernel))
private def w55_9 : List Int := [6,-1,-1,6,-1,-6,-6,-1,-1,6,-1,-1]
private theorem k55_9 : ClosedSkeleton12 w55_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w55_10 : List Int := [1,-6,-1,-1,-6,-6,-6,-1,-1,6,-1,-1]
private theorem k55_10 : ClosedSkeleton12 w55_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w55_11 : List Int := [1,-6,1,1,-6,-6,-6,-1,-1,6,-1,-1]
private theorem k55_11 : ClosedSkeleton12 w55_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket55 : List (List Int) := [w55_0,w55_1,w55_2,w55_3,w55_4,w55_5,w55_6,w55_7,w55_8,w55_9,w55_10,w55_11]
private theorem cov55 : dfaShardWords suffix55 6 = bucket55 := by decide +kernel
theorem close55 (v : List Int) (hv : v ∈ dfaShardWords suffix55 6) : ClosedSkeleton12 v := by
  rw [cov55] at hv
  simp only [bucket55,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k55_0
  · exact hv.symm ▸ k55_1
  · exact hv.symm ▸ k55_2
  · exact hv.symm ▸ k55_3
  · exact hv.symm ▸ k55_4
  · exact hv.symm ▸ k55_5
  · exact hv.symm ▸ k55_6
  · exact hv.symm ▸ k55_7
  · exact hv.symm ▸ k55_8
  · exact hv.symm ▸ k55_9
  · exact hv.symm ▸ k55_10
  · exact hv.symm ▸ k55_11
#print axioms close55
end AK3.Cost13.Batch
