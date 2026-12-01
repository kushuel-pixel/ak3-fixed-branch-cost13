import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix871 : List Int := [1,6,-1,6,1,6]
private def w871_0 : List Int := [-6,-6,1,6,1,1,1,6,-1,6,1,6]
private theorem k871_0 : ClosedSkeleton12 w871_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w871_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w871_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w871_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w871_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w871_0 28 (by decide +kernel))
private def w871_1 : List Int := [-1,6,-1,-6,-6,1,1,6,-1,6,1,6]
private theorem k871_1 : ClosedSkeleton12 w871_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w871_2 : List Int := [1,1,6,-1,6,1,1,6,-1,6,1,6]
private theorem k871_2 : ClosedSkeleton12 w871_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w871_3 : List Int := [1,6,6,-1,-1,-6,1,6,-1,6,1,6]
private theorem k871_3 : ClosedSkeleton12 w871_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w871_4 : List Int := [-1,-1,6,6,-1,-6,1,6,-1,6,1,6]
private theorem k871_4 : ClosedSkeleton12 w871_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w871_5 : List Int := [1,6,6,1,1,-6,1,6,-1,6,1,6]
private theorem k871_5 : ClosedSkeleton12 w871_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w871_6 : List Int := [-1,-1,6,6,1,-6,1,6,-1,6,1,6]
private theorem k871_6 : ClosedSkeleton12 w871_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w871_7 : List Int := [-6,-1,6,-1,-6,-6,1,6,-1,6,1,6]
private theorem k871_7 : ClosedSkeleton12 w871_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w871_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w871_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w871_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w871_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w871_7 28 (by decide +kernel))
private def w871_8 : List Int := [1,-6,-6,-6,-6,-6,1,6,-1,6,1,6]
private theorem k871_8 : ClosedSkeleton12 w871_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w871_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w871_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w871_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w871_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w871_8 28 (by decide +kernel))
private def w871_9 : List Int := [-1,-1,-1,-1,-1,6,1,6,-1,6,1,6]
private theorem k871_9 : ClosedSkeleton12 w871_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w871_10 : List Int := [-6,1,1,6,-1,6,1,6,-1,6,1,6]
private theorem k871_10 : ClosedSkeleton12 w871_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w871_11 : List Int := [1,-6,-1,-1,6,6,1,6,-1,6,1,6]
private theorem k871_11 : ClosedSkeleton12 w871_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w871_12 : List Int := [1,-6,1,1,6,6,1,6,-1,6,1,6]
private theorem k871_12 : ClosedSkeleton12 w871_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket871 : List (List Int) := [w871_0,w871_1,w871_2,w871_3,w871_4,w871_5,w871_6,w871_7,w871_8,w871_9,w871_10,w871_11,w871_12]
private theorem cov871 : dfaShardWords suffix871 6 = bucket871 := by decide +kernel
theorem close871 (v : List Int) (hv : v ∈ dfaShardWords suffix871 6) : ClosedSkeleton12 v := by
  rw [cov871] at hv
  simp only [bucket871,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k871_0
  · exact hv.symm ▸ k871_1
  · exact hv.symm ▸ k871_2
  · exact hv.symm ▸ k871_3
  · exact hv.symm ▸ k871_4
  · exact hv.symm ▸ k871_5
  · exact hv.symm ▸ k871_6
  · exact hv.symm ▸ k871_7
  · exact hv.symm ▸ k871_8
  · exact hv.symm ▸ k871_9
  · exact hv.symm ▸ k871_10
  · exact hv.symm ▸ k871_11
  · exact hv.symm ▸ k871_12
#print axioms close871
end AK3.Cost13.Batch
