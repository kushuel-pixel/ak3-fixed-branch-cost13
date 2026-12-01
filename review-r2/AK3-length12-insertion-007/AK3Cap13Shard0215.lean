import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix215 : List Int := [6,6,6,1,6,-1]
private def w215_0 : List Int := [6,6,-1,-1,-1,-1,6,6,6,1,6,-1]
private theorem k215_0 : ClosedSkeleton12 w215_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w215_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w215_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w215_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w215_0 22 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w215_0 28 (by decide +kernel))
private def w215_1 : List Int := [-1,6,6,-1,-1,-1,6,6,6,1,6,-1]
private theorem k215_1 : ClosedSkeleton12 w215_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w215_2 : List Int := [-6,-1,6,1,-6,-1,6,6,6,1,6,-1]
private theorem k215_2 : ClosedSkeleton12 w215_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w215_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w215_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w215_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w215_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w215_2 28 (by decide +kernel))
private def w215_3 : List Int := [6,-1,-6,1,6,-1,6,6,6,1,6,-1]
private theorem k215_3 : ClosedSkeleton12 w215_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w215_4 : List Int := [6,-1,6,1,6,-1,6,6,6,1,6,-1]
private theorem k215_4 : ClosedSkeleton12 w215_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w215_5 : List Int := [-1,-1,-1,6,6,-1,6,6,6,1,6,-1]
private theorem k215_5 : ClosedSkeleton12 w215_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w215_6 : List Int := [1,1,1,6,6,-1,6,6,6,1,6,-1]
private theorem k215_6 : ClosedSkeleton12 w215_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w215_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w215_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w215_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w215_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w215_6 28 (by decide +kernel))
private def w215_7 : List Int := [-1,6,6,1,1,1,6,6,6,1,6,-1]
private theorem k215_7 : ClosedSkeleton12 w215_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w215_8 : List Int := [-6,-6,-6,-6,1,1,6,6,6,1,6,-1]
private theorem k215_8 : ClosedSkeleton12 w215_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w215_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w215_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w215_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w215_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w215_8 28 (by decide +kernel))
private def w215_9 : List Int := [-6,1,6,-1,-6,1,6,6,6,1,6,-1]
private theorem k215_9 : ClosedSkeleton12 w215_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w215_10 : List Int := [-6,1,6,1,-6,1,6,6,6,1,6,-1]
private theorem k215_10 : ClosedSkeleton12 w215_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w215_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w215_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w215_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w215_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w215_10 28 gates3 roots3) links3 (by decide +kernel)))
private def w215_11 : List Int := [6,1,-6,-1,6,1,6,6,6,1,6,-1]
private theorem k215_11 : ClosedSkeleton12 w215_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w215_12 : List Int := [-1,6,1,-6,-1,6,6,6,6,1,6,-1]
private theorem k215_12 : ClosedSkeleton12 w215_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w215_13 : List Int := [-1,6,1,6,-1,6,6,6,6,1,6,-1]
private theorem k215_13 : ClosedSkeleton12 w215_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w215_14 : List Int := [1,6,-1,-6,1,6,6,6,6,1,6,-1]
private theorem k215_14 : ClosedSkeleton12 w215_14 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w215_14 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w215_14 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w215_14 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w215_14 22 (by decide +kernel))
  · rw [h]
    right; left
    change testPairs (readPairs w215_14 28 gates3 roots3) links3 = false
    have hp : readPairs w215_14 28 gates3 roots3 = [(code 53,code 25),(code 2,code 44),(code 27,code 26),(code 4,code 34),(code 50,code 50),(code 52,code 34),(code 47,code 36),(code 52,code 57),(code 12,code 48),(code 39,code 26),(code 46,code 46),(code 10,code 26),(code 8,code 31),(code 10,code 23),(code 3,code 34),(code 19,code 48),(code 32,code 32),(code 2,code 48)] := by decide +kernel
    rw [hp] <;> decide +kernel
private def w215_15 : List Int := [-1,-1,-1,-1,6,6,6,6,6,1,6,-1]
private theorem k215_15 : ClosedSkeleton12 w215_15 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w215_16 : List Int := [-6,1,1,6,6,6,6,6,6,1,6,-1]
private theorem k215_16 : ClosedSkeleton12 w215_16 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket215 : List (List Int) := [w215_0,w215_1,w215_2,w215_3,w215_4,w215_5,w215_6,w215_7,w215_8,w215_9,w215_10,w215_11,w215_12,w215_13,w215_14,w215_15,w215_16]
private theorem cov215 : dfaShardWords suffix215 6 = bucket215 := by decide +kernel
theorem close215 (v : List Int) (hv : v ∈ dfaShardWords suffix215 6) : ClosedSkeleton12 v := by
  rw [cov215] at hv
  simp only [bucket215,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k215_0
  · exact hv.symm ▸ k215_1
  · exact hv.symm ▸ k215_2
  · exact hv.symm ▸ k215_3
  · exact hv.symm ▸ k215_4
  · exact hv.symm ▸ k215_5
  · exact hv.symm ▸ k215_6
  · exact hv.symm ▸ k215_7
  · exact hv.symm ▸ k215_8
  · exact hv.symm ▸ k215_9
  · exact hv.symm ▸ k215_10
  · exact hv.symm ▸ k215_11
  · exact hv.symm ▸ k215_12
  · exact hv.symm ▸ k215_13
  · exact hv.symm ▸ k215_14
  · exact hv.symm ▸ k215_15
  · exact hv.symm ▸ k215_16
#print axioms close215
end AK3.Cost13.Batch
