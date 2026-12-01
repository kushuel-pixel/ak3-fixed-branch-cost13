import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix348 : List Int := [-1,6,6,-1,-6,1]
private def w348_0 : List Int := [1,6,1,6,-1,-1,-1,6,6,-1,-6,1]
private theorem k348_0 : ClosedSkeleton12 w348_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w348_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w348_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w348_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w348_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w348_0 28 (by decide +kernel))
private def w348_1 : List Int := [6,1,6,6,-1,-1,-1,6,6,-1,-6,1]
private theorem k348_1 : ClosedSkeleton12 w348_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w348_2 : List Int := [6,6,-1,-1,-6,-1,-1,6,6,-1,-6,1]
private theorem k348_2 : ClosedSkeleton12 w348_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w348_3 : List Int := [-1,6,6,-1,-6,-1,-1,6,6,-1,-6,1]
private theorem k348_3 : ClosedSkeleton12 w348_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w348_4 : List Int := [-6,-1,-1,6,6,-1,-1,6,6,-1,-6,1]
private theorem k348_4 : ClosedSkeleton12 w348_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w348_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w348_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w348_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w348_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w348_4 28 (by decide +kernel))
private def w348_5 : List Int := [6,6,-1,-6,-1,-6,-1,6,6,-1,-6,1]
private theorem k348_5 : ClosedSkeleton12 w348_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w348_6 : List Int := [-6,-1,-6,1,1,-6,-1,6,6,-1,-6,1]
private theorem k348_6 : ClosedSkeleton12 w348_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w348_7 : List Int := [-1,-1,6,-1,-6,-6,-1,6,6,-1,-6,1]
private theorem k348_7 : ClosedSkeleton12 w348_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w348_8 : List Int := [6,1,6,-1,-1,6,-1,6,6,-1,-6,1]
private theorem k348_8 : ClosedSkeleton12 w348_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w348_9 : List Int := [-6,-6,1,6,1,6,-1,6,6,-1,-6,1]
private theorem k348_9 : ClosedSkeleton12 w348_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w348_10 : List Int := [1,1,6,-1,6,6,-1,6,6,-1,-6,1]
private theorem k348_10 : ClosedSkeleton12 w348_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w348_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w348_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w348_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w348_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w348_10 28 (by decide +kernel))
def bucket348 : List (List Int) := [w348_0,w348_1,w348_2,w348_3,w348_4,w348_5,w348_6,w348_7,w348_8,w348_9,w348_10]
private theorem cov348 : dfaShardWords suffix348 6 = bucket348 := by decide +kernel
theorem close348 (v : List Int) (hv : v ∈ dfaShardWords suffix348 6) : ClosedSkeleton12 v := by
  rw [cov348] at hv
  simp only [bucket348,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k348_0
  · exact hv.symm ▸ k348_1
  · exact hv.symm ▸ k348_2
  · exact hv.symm ▸ k348_3
  · exact hv.symm ▸ k348_4
  · exact hv.symm ▸ k348_5
  · exact hv.symm ▸ k348_6
  · exact hv.symm ▸ k348_7
  · exact hv.symm ▸ k348_8
  · exact hv.symm ▸ k348_9
  · exact hv.symm ▸ k348_10
#print axioms close348
end AK3.Cost13.Batch
