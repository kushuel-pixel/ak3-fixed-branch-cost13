import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix879 : List Int := [-1,6,1,6,1,6]
private def w879_0 : List Int := [1,6,6,-1,-1,-6,-1,6,1,6,1,6]
private theorem k879_0 : ClosedSkeleton12 w879_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w879_1 : List Int := [-1,-1,6,6,-1,-6,-1,6,1,6,1,6]
private theorem k879_1 : ClosedSkeleton12 w879_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w879_2 : List Int := [1,6,6,1,1,-6,-1,6,1,6,1,6]
private theorem k879_2 : ClosedSkeleton12 w879_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w879_3 : List Int := [-1,-1,6,6,1,-6,-1,6,1,6,1,6]
private theorem k879_3 : ClosedSkeleton12 w879_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w879_4 : List Int := [-6,-1,6,-1,-6,-6,-1,6,1,6,1,6]
private theorem k879_4 : ClosedSkeleton12 w879_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w879_5 : List Int := [1,-6,-6,-6,-6,-6,-1,6,1,6,1,6]
private theorem k879_5 : ClosedSkeleton12 w879_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w879_6 : List Int := [-1,-1,-1,-1,-1,6,-1,6,1,6,1,6]
private theorem k879_6 : ClosedSkeleton12 w879_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w879_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w879_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w879_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w879_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w879_6 28 (by decide +kernel))
private def w879_7 : List Int := [-6,1,1,6,-1,6,-1,6,1,6,1,6]
private theorem k879_7 : ClosedSkeleton12 w879_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w879_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w879_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w879_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w879_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w879_7 28 (by decide +kernel))
private def w879_8 : List Int := [1,-6,-1,-1,6,6,-1,6,1,6,1,6]
private theorem k879_8 : ClosedSkeleton12 w879_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w879_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w879_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w879_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w879_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w879_8 28 (by decide +kernel))
private def w879_9 : List Int := [1,-6,1,1,6,6,-1,6,1,6,1,6]
private theorem k879_9 : ClosedSkeleton12 w879_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w879_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w879_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w879_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w879_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w879_9 28 (by decide +kernel))
def bucket879 : List (List Int) := [w879_0,w879_1,w879_2,w879_3,w879_4,w879_5,w879_6,w879_7,w879_8,w879_9]
private theorem cov879 : dfaShardWords suffix879 6 = bucket879 := by decide +kernel
theorem close879 (v : List Int) (hv : v ∈ dfaShardWords suffix879 6) : ClosedSkeleton12 v := by
  rw [cov879] at hv
  simp only [bucket879,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k879_0
  · exact hv.symm ▸ k879_1
  · exact hv.symm ▸ k879_2
  · exact hv.symm ▸ k879_3
  · exact hv.symm ▸ k879_4
  · exact hv.symm ▸ k879_5
  · exact hv.symm ▸ k879_6
  · exact hv.symm ▸ k879_7
  · exact hv.symm ▸ k879_8
  · exact hv.symm ▸ k879_9
#print axioms close879
end AK3.Cost13.Batch
