import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix394 : List Int := [1,6,1,-6,-6,1]
private def w394_0 : List Int := [-1,-1,-6,-6,1,1,1,6,1,-6,-6,1]
private theorem k394_0 : ClosedSkeleton12 w394_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w394_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w394_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w394_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w394_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w394_0 28 (by decide +kernel))
private def w394_1 : List Int := [-6,1,-6,1,-6,1,1,6,1,-6,-6,1]
private theorem k394_1 : ClosedSkeleton12 w394_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w394_2 : List Int := [-6,-6,1,-6,-6,1,1,6,1,-6,-6,1]
private theorem k394_2 : ClosedSkeleton12 w394_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w394_3 : List Int := [6,-1,-6,-1,6,1,1,6,1,-6,-6,1]
private theorem k394_3 : ClosedSkeleton12 w394_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w394_4 : List Int := [6,-1,6,-1,6,1,1,6,1,-6,-6,1]
private theorem k394_4 : ClosedSkeleton12 w394_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w394_5 : List Int := [-1,-6,-1,-6,-1,-6,1,6,1,-6,-6,1]
private theorem k394_5 : ClosedSkeleton12 w394_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w394_6 : List Int := [-6,1,6,6,-1,-6,1,6,1,-6,-6,1]
private theorem k394_6 : ClosedSkeleton12 w394_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w394_7 : List Int := [1,6,1,6,1,-6,1,6,1,-6,-6,1]
private theorem k394_7 : ClosedSkeleton12 w394_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w394_8 : List Int := [6,1,6,6,1,-6,1,6,1,-6,-6,1]
private theorem k394_8 : ClosedSkeleton12 w394_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w394_9 : List Int := [-1,-6,-6,-1,-6,-6,1,6,1,-6,-6,1]
private theorem k394_9 : ClosedSkeleton12 w394_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w394_10 : List Int := [-6,-1,6,6,-1,6,1,6,1,-6,-6,1]
private theorem k394_10 : ClosedSkeleton12 w394_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w394_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w394_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w394_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w394_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w394_10 28 (by decide +kernel))
private def w394_11 : List Int := [1,1,6,1,1,6,1,6,1,-6,-6,1]
private theorem k394_11 : ClosedSkeleton12 w394_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w394_12 : List Int := [-1,6,1,-6,1,6,1,6,1,-6,-6,1]
private theorem k394_12 : ClosedSkeleton12 w394_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w394_13 : List Int := [-1,6,1,6,1,6,1,6,1,-6,-6,1]
private theorem k394_13 : ClosedSkeleton12 w394_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket394 : List (List Int) := [w394_0,w394_1,w394_2,w394_3,w394_4,w394_5,w394_6,w394_7,w394_8,w394_9,w394_10,w394_11,w394_12,w394_13]
private theorem cov394 : dfaShardWords suffix394 6 = bucket394 := by decide +kernel
theorem close394 (v : List Int) (hv : v ∈ dfaShardWords suffix394 6) : ClosedSkeleton12 v := by
  rw [cov394] at hv
  simp only [bucket394,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k394_0
  · exact hv.symm ▸ k394_1
  · exact hv.symm ▸ k394_2
  · exact hv.symm ▸ k394_3
  · exact hv.symm ▸ k394_4
  · exact hv.symm ▸ k394_5
  · exact hv.symm ▸ k394_6
  · exact hv.symm ▸ k394_7
  · exact hv.symm ▸ k394_8
  · exact hv.symm ▸ k394_9
  · exact hv.symm ▸ k394_10
  · exact hv.symm ▸ k394_11
  · exact hv.symm ▸ k394_12
  · exact hv.symm ▸ k394_13
#print axioms close394
end AK3.Cost13.Batch
