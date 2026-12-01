import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix168 : List Int := [-1,6,-1,-1,6,-1]
private def w168_0 : List Int := [6,6,-1,-6,-1,-1,-1,6,-1,-1,6,-1]
private theorem k168_0 : ClosedSkeleton12 w168_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w168_1 : List Int := [-1,-1,6,-1,-6,-1,-1,6,-1,-1,6,-1]
private theorem k168_1 : ClosedSkeleton12 w168_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w168_2 : List Int := [1,6,-1,6,6,-1,-1,6,-1,-1,6,-1]
private theorem k168_2 : ClosedSkeleton12 w168_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w168_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w168_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w168_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w168_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w168_2 28 (by decide +kernel))
private def w168_3 : List Int := [-1,-6,-6,-1,-1,-6,-1,6,-1,-1,6,-1]
private theorem k168_3 : ClosedSkeleton12 w168_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w168_4 : List Int := [-6,1,1,-6,1,-6,-1,6,-1,-1,6,-1]
private theorem k168_4 : ClosedSkeleton12 w168_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w168_5 : List Int := [1,1,-6,-6,1,-6,-1,6,-1,-1,6,-1]
private theorem k168_5 : ClosedSkeleton12 w168_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w168_6 : List Int := [-1,6,-1,-1,-6,-6,-1,6,-1,-1,6,-1]
private theorem k168_6 : ClosedSkeleton12 w168_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w168_7 : List Int := [-6,-1,-6,1,-6,-6,-1,6,-1,-1,6,-1]
private theorem k168_7 : ClosedSkeleton12 w168_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w168_8 : List Int := [-1,-6,-6,-1,-1,6,-1,6,-1,-1,6,-1]
private theorem k168_8 : ClosedSkeleton12 w168_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w168_9 : List Int := [-6,1,1,-6,1,6,-1,6,-1,-1,6,-1]
private theorem k168_9 : ClosedSkeleton12 w168_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w168_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w168_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w168_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w168_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w168_9 28 (by decide +kernel))
private def w168_10 : List Int := [1,1,-6,-6,1,6,-1,6,-1,-1,6,-1]
private theorem k168_10 : ClosedSkeleton12 w168_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w168_11 : List Int := [-1,6,-1,-1,6,6,-1,6,-1,-1,6,-1]
private theorem k168_11 : ClosedSkeleton12 w168_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w168_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w168_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w168_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w168_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w168_11 28 (by decide +kernel))
private def w168_12 : List Int := [-6,-1,-6,1,6,6,-1,6,-1,-1,6,-1]
private theorem k168_12 : ClosedSkeleton12 w168_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket168 : List (List Int) := [w168_0,w168_1,w168_2,w168_3,w168_4,w168_5,w168_6,w168_7,w168_8,w168_9,w168_10,w168_11,w168_12]
private theorem cov168 : dfaShardWords suffix168 6 = bucket168 := by decide +kernel
theorem close168 (v : List Int) (hv : v ∈ dfaShardWords suffix168 6) : ClosedSkeleton12 v := by
  rw [cov168] at hv
  simp only [bucket168,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k168_0
  · exact hv.symm ▸ k168_1
  · exact hv.symm ▸ k168_2
  · exact hv.symm ▸ k168_3
  · exact hv.symm ▸ k168_4
  · exact hv.symm ▸ k168_5
  · exact hv.symm ▸ k168_6
  · exact hv.symm ▸ k168_7
  · exact hv.symm ▸ k168_8
  · exact hv.symm ▸ k168_9
  · exact hv.symm ▸ k168_10
  · exact hv.symm ▸ k168_11
  · exact hv.symm ▸ k168_12
#print axioms close168
end AK3.Cost13.Batch
