import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix311 : List Int := [-6,-6,1,6,1,1]
private def w311_0 : List Int := [-1,-6,-6,-1,-1,-1,-6,-6,1,6,1,1]
private theorem k311_0 : ClosedSkeleton12 w311_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w311_1 : List Int := [-1,6,-1,-1,-6,-1,-6,-6,1,6,1,1]
private theorem k311_1 : ClosedSkeleton12 w311_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w311_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w311_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w311_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w311_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w311_1 28 (by decide +kernel))
private def w311_2 : List Int := [-6,-1,-6,1,-6,-1,-6,-6,1,6,1,1]
private theorem k311_2 : ClosedSkeleton12 w311_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w311_3 : List Int := [-1,6,-1,-1,6,-1,-6,-6,1,6,1,1]
private theorem k311_3 : ClosedSkeleton12 w311_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w311_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w311_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w311_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w311_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w311_3 28 (by decide +kernel))
private def w311_4 : List Int := [-6,-1,-6,1,6,-1,-6,-6,1,6,1,1]
private theorem k311_4 : ClosedSkeleton12 w311_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w311_5 : List Int := [-1,-6,-6,1,1,1,-6,-6,1,6,1,1]
private theorem k311_5 : ClosedSkeleton12 w311_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w311_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w311_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w311_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w311_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w311_5 28 (by decide +kernel))
private def w311_6 : List Int := [1,6,1,1,-6,1,-6,-6,1,6,1,1]
private theorem k311_6 : ClosedSkeleton12 w311_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w311_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w311_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w311_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w311_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w311_6 28 (by decide +kernel))
private def w311_7 : List Int := [6,1,6,1,-6,1,-6,-6,1,6,1,1]
private theorem k311_7 : ClosedSkeleton12 w311_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w311_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w311_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w311_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w311_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w311_7 28 (by decide +kernel))
private def w311_8 : List Int := [-6,1,-6,-1,6,1,-6,-6,1,6,1,1]
private theorem k311_8 : ClosedSkeleton12 w311_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w311_9 : List Int := [6,1,-6,1,6,1,-6,-6,1,6,1,1]
private theorem k311_9 : ClosedSkeleton12 w311_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w311_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w311_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w311_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w311_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w311_9 28 (by decide +kernel))
private def w311_10 : List Int := [-6,-1,-1,-1,-1,-6,-6,-6,1,6,1,1]
private theorem k311_10 : ClosedSkeleton12 w311_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w311_11 : List Int := [-1,-1,-1,-1,-6,-6,-6,-6,1,6,1,1]
private theorem k311_11 : ClosedSkeleton12 w311_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket311 : List (List Int) := [w311_0,w311_1,w311_2,w311_3,w311_4,w311_5,w311_6,w311_7,w311_8,w311_9,w311_10,w311_11]
private theorem cov311 : dfaShardWords suffix311 6 = bucket311 := by decide +kernel
theorem close311 (v : List Int) (hv : v ∈ dfaShardWords suffix311 6) : ClosedSkeleton12 v := by
  rw [cov311] at hv
  simp only [bucket311,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k311_0
  · exact hv.symm ▸ k311_1
  · exact hv.symm ▸ k311_2
  · exact hv.symm ▸ k311_3
  · exact hv.symm ▸ k311_4
  · exact hv.symm ▸ k311_5
  · exact hv.symm ▸ k311_6
  · exact hv.symm ▸ k311_7
  · exact hv.symm ▸ k311_8
  · exact hv.symm ▸ k311_9
  · exact hv.symm ▸ k311_10
  · exact hv.symm ▸ k311_11
#print axioms close311
end AK3.Cost13.Batch
