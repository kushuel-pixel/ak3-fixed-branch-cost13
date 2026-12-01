import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix121 : List Int := [-6,1,-6,1,-6,-1]
private def w121_0 : List Int := [6,1,6,-1,-1,-1,-6,1,-6,1,-6,-1]
private theorem k121_0 : ClosedSkeleton12 w121_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w121_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w121_0 10 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w121_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w121_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w121_0 28 (by decide +kernel))
private def w121_1 : List Int := [-1,6,-1,-6,-6,-1,-6,1,-6,1,-6,-1]
private theorem k121_1 : ClosedSkeleton12 w121_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w121_2 : List Int := [1,1,6,-1,6,-1,-6,1,-6,1,-6,-1]
private theorem k121_2 : ClosedSkeleton12 w121_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w121_3 : List Int := [1,6,1,1,1,1,-6,1,-6,1,-6,-1]
private theorem k121_3 : ClosedSkeleton12 w121_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w121_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w121_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w121_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w121_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w121_3 28 (by decide +kernel))
private def w121_4 : List Int := [6,1,6,1,1,1,-6,1,-6,1,-6,-1]
private theorem k121_4 : ClosedSkeleton12 w121_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w121_5 : List Int := [-1,-1,-6,-1,-6,1,-6,1,-6,1,-6,-1]
private theorem k121_5 : ClosedSkeleton12 w121_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w121_6 : List Int := [-1,-1,-6,1,-6,1,-6,1,-6,1,-6,-1]
private theorem k121_6 : ClosedSkeleton12 w121_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w121_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w121_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w121_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w121_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w121_6 28 (by decide +kernel))
private def w121_7 : List Int := [-6,-6,-6,1,6,1,-6,1,-6,1,-6,-1]
private theorem k121_7 : ClosedSkeleton12 w121_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w121_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w121_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w121_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w121_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w121_7 28 (by decide +kernel))
private def w121_8 : List Int := [6,6,6,1,6,1,-6,1,-6,1,-6,-1]
private theorem k121_8 : ClosedSkeleton12 w121_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w121_9 : List Int := [1,-6,-1,6,6,1,-6,1,-6,1,-6,-1]
private theorem k121_9 : ClosedSkeleton12 w121_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w121_10 : List Int := [1,-6,1,6,6,1,-6,1,-6,1,-6,-1]
private theorem k121_10 : ClosedSkeleton12 w121_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w121_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w121_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w121_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w121_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w121_10 28 (by decide +kernel))
private def w121_11 : List Int := [-6,-1,-1,-6,1,-6,-6,1,-6,1,-6,-1]
private theorem k121_11 : ClosedSkeleton12 w121_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w121_12 : List Int := [6,-1,-6,-1,-6,-6,-6,1,-6,1,-6,-1]
private theorem k121_12 : ClosedSkeleton12 w121_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w121_13 : List Int := [6,-1,6,-1,-6,-6,-6,1,-6,1,-6,-1]
private theorem k121_13 : ClosedSkeleton12 w121_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket121 : List (List Int) := [w121_0,w121_1,w121_2,w121_3,w121_4,w121_5,w121_6,w121_7,w121_8,w121_9,w121_10,w121_11,w121_12,w121_13]
private theorem cov121 : dfaShardWords suffix121 6 = bucket121 := by decide +kernel
theorem close121 (v : List Int) (hv : v ∈ dfaShardWords suffix121 6) : ClosedSkeleton12 v := by
  rw [cov121] at hv
  simp only [bucket121,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k121_0
  · exact hv.symm ▸ k121_1
  · exact hv.symm ▸ k121_2
  · exact hv.symm ▸ k121_3
  · exact hv.symm ▸ k121_4
  · exact hv.symm ▸ k121_5
  · exact hv.symm ▸ k121_6
  · exact hv.symm ▸ k121_7
  · exact hv.symm ▸ k121_8
  · exact hv.symm ▸ k121_9
  · exact hv.symm ▸ k121_10
  · exact hv.symm ▸ k121_11
  · exact hv.symm ▸ k121_12
  · exact hv.symm ▸ k121_13
#print axioms close121
end AK3.Cost13.Batch
