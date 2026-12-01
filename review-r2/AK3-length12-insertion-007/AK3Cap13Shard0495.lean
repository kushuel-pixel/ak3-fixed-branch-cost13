import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix495 : List Int := [-1,-1,-6,-1,-1,-6]
private def w495_0 : List Int := [6,1,6,-1,-1,-1,-1,-1,-6,-1,-1,-6]
private theorem k495_0 : ClosedSkeleton12 w495_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w495_1 : List Int := [-1,6,-1,-6,-6,-1,-1,-1,-6,-1,-1,-6]
private theorem k495_1 : ClosedSkeleton12 w495_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w495_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w495_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w495_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w495_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w495_1 28 (by decide +kernel))
private def w495_2 : List Int := [1,1,6,-1,6,-1,-1,-1,-6,-1,-1,-6]
private theorem k495_2 : ClosedSkeleton12 w495_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w495_3 : List Int := [-6,-1,-1,-6,1,-6,-1,-1,-6,-1,-1,-6]
private theorem k495_3 : ClosedSkeleton12 w495_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w495_4 : List Int := [6,-1,-6,-1,-6,-6,-1,-1,-6,-1,-1,-6]
private theorem k495_4 : ClosedSkeleton12 w495_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w495_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w495_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w495_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w495_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w495_4 28 (by decide +kernel))
private def w495_5 : List Int := [6,-1,6,-1,-6,-6,-1,-1,-6,-1,-1,-6]
private theorem k495_5 : ClosedSkeleton12 w495_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w495_6 : List Int := [6,1,1,-6,-1,6,-1,-1,-6,-1,-1,-6]
private theorem k495_6 : ClosedSkeleton12 w495_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w495_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w495_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w495_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w495_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w495_6 28 (by decide +kernel))
private def w495_7 : List Int := [6,1,1,6,-1,6,-1,-1,-6,-1,-1,-6]
private theorem k495_7 : ClosedSkeleton12 w495_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w495_8 : List Int := [6,6,6,6,1,6,-1,-1,-6,-1,-1,-6]
private theorem k495_8 : ClosedSkeleton12 w495_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w495_9 : List Int := [-6,1,-6,1,6,6,-1,-1,-6,-1,-1,-6]
private theorem k495_9 : ClosedSkeleton12 w495_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket495 : List (List Int) := [w495_0,w495_1,w495_2,w495_3,w495_4,w495_5,w495_6,w495_7,w495_8,w495_9]
private theorem cov495 : dfaShardWords suffix495 6 = bucket495 := by decide +kernel
theorem close495 (v : List Int) (hv : v ∈ dfaShardWords suffix495 6) : ClosedSkeleton12 v := by
  rw [cov495] at hv
  simp only [bucket495,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k495_0
  · exact hv.symm ▸ k495_1
  · exact hv.symm ▸ k495_2
  · exact hv.symm ▸ k495_3
  · exact hv.symm ▸ k495_4
  · exact hv.symm ▸ k495_5
  · exact hv.symm ▸ k495_6
  · exact hv.symm ▸ k495_7
  · exact hv.symm ▸ k495_8
  · exact hv.symm ▸ k495_9
#print axioms close495
end AK3.Cost13.Batch
