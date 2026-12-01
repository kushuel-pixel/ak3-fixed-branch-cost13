import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix447 : List Int := [-1,-6,-6,1,6,1]
private def w447_0 : List Int := [1,-6,-1,-6,-1,-1,-1,-6,-6,1,6,1]
private theorem k447_0 : ClosedSkeleton12 w447_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w447_1 : List Int := [1,-6,1,-6,-1,-1,-1,-6,-6,1,6,1]
private theorem k447_1 : ClosedSkeleton12 w447_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w447_2 : List Int := [-1,-6,-6,-1,6,-1,-1,-6,-6,1,6,1]
private theorem k447_2 : ClosedSkeleton12 w447_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w447_3 : List Int := [-6,1,-6,-1,-1,-6,-1,-6,-6,1,6,1]
private theorem k447_3 : ClosedSkeleton12 w447_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w447_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w447_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w447_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w447_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w447_3 28 (by decide +kernel))
private def w447_4 : List Int := [6,6,1,-6,1,-6,-1,-6,-6,1,6,1]
private theorem k447_4 : ClosedSkeleton12 w447_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w447_5 : List Int := [1,6,1,-6,-6,-6,-1,-6,-6,1,6,1]
private theorem k447_5 : ClosedSkeleton12 w447_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w447_6 : List Int := [-6,-6,-1,-6,-1,6,-1,-6,-6,1,6,1]
private theorem k447_6 : ClosedSkeleton12 w447_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w447_7 : List Int := [-6,-6,-1,6,-1,6,-1,-6,-6,1,6,1]
private theorem k447_7 : ClosedSkeleton12 w447_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w447_8 : List Int := [6,-1,-6,1,1,6,-1,-6,-6,1,6,1]
private theorem k447_8 : ClosedSkeleton12 w447_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w447_9 : List Int := [6,-1,6,1,1,6,-1,-6,-6,1,6,1]
private theorem k447_9 : ClosedSkeleton12 w447_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w447_10 : List Int := [-1,-1,-1,6,1,6,-1,-6,-6,1,6,1]
private theorem k447_10 : ClosedSkeleton12 w447_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w447_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w447_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w447_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w447_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w447_10 28 (by decide +kernel))
private def w447_11 : List Int := [1,1,1,6,1,6,-1,-6,-6,1,6,1]
private theorem k447_11 : ClosedSkeleton12 w447_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w447_12 : List Int := [1,6,1,6,6,6,-1,-6,-6,1,6,1]
private theorem k447_12 : ClosedSkeleton12 w447_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w447_13 : List Int := [6,1,6,6,6,6,-1,-6,-6,1,6,1]
private theorem k447_13 : ClosedSkeleton12 w447_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket447 : List (List Int) := [w447_0,w447_1,w447_2,w447_3,w447_4,w447_5,w447_6,w447_7,w447_8,w447_9,w447_10,w447_11,w447_12,w447_13]
private theorem cov447 : dfaShardWords suffix447 6 = bucket447 := by decide +kernel
theorem close447 (v : List Int) (hv : v ∈ dfaShardWords suffix447 6) : ClosedSkeleton12 v := by
  rw [cov447] at hv
  simp only [bucket447,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k447_0
  · exact hv.symm ▸ k447_1
  · exact hv.symm ▸ k447_2
  · exact hv.symm ▸ k447_3
  · exact hv.symm ▸ k447_4
  · exact hv.symm ▸ k447_5
  · exact hv.symm ▸ k447_6
  · exact hv.symm ▸ k447_7
  · exact hv.symm ▸ k447_8
  · exact hv.symm ▸ k447_9
  · exact hv.symm ▸ k447_10
  · exact hv.symm ▸ k447_11
  · exact hv.symm ▸ k447_12
  · exact hv.symm ▸ k447_13
#print axioms close447
end AK3.Cost13.Batch
