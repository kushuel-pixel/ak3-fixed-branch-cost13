import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix177 : List Int := [-1,-6,-6,-1,6,-1]
private def w177_0 : List Int := [-1,-6,-1,-6,-1,-1,-1,-6,-6,-1,6,-1]
private theorem k177_0 : ClosedSkeleton12 w177_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w177_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w177_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w177_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w177_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w177_0 28 (by decide +kernel))
private def w177_1 : List Int := [-6,1,6,6,-1,-1,-1,-6,-6,-1,6,-1]
private theorem k177_1 : ClosedSkeleton12 w177_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w177_2 : List Int := [-1,-6,-6,-1,-6,-1,-1,-6,-6,-1,6,-1]
private theorem k177_2 : ClosedSkeleton12 w177_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w177_3 : List Int := [1,-6,-6,-1,6,-1,-1,-6,-6,-1,6,-1]
private theorem k177_3 : ClosedSkeleton12 w177_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w177_4 : List Int := [-6,-6,-1,-6,-1,-6,-1,-6,-6,-1,6,-1]
private theorem k177_4 : ClosedSkeleton12 w177_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w177_5 : List Int := [-6,-6,-1,6,-1,-6,-1,-6,-6,-1,6,-1]
private theorem k177_5 : ClosedSkeleton12 w177_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w177_6 : List Int := [6,-1,-6,1,1,-6,-1,-6,-6,-1,6,-1]
private theorem k177_6 : ClosedSkeleton12 w177_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w177_7 : List Int := [6,-1,6,1,1,-6,-1,-6,-6,-1,6,-1]
private theorem k177_7 : ClosedSkeleton12 w177_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w177_8 : List Int := [-1,-1,-1,6,1,-6,-1,-6,-6,-1,6,-1]
private theorem k177_8 : ClosedSkeleton12 w177_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w177_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w177_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w177_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w177_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w177_8 28 (by decide +kernel))
private def w177_9 : List Int := [1,1,1,6,1,-6,-1,-6,-6,-1,6,-1]
private theorem k177_9 : ClosedSkeleton12 w177_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w177_10 : List Int := [-1,-1,6,1,-6,-6,-1,-6,-6,-1,6,-1]
private theorem k177_10 : ClosedSkeleton12 w177_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w177_11 : List Int := [6,1,-6,-6,-6,-6,-1,-6,-6,-1,6,-1]
private theorem k177_11 : ClosedSkeleton12 w177_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket177 : List (List Int) := [w177_0,w177_1,w177_2,w177_3,w177_4,w177_5,w177_6,w177_7,w177_8,w177_9,w177_10,w177_11]
private theorem cov177 : dfaShardWords suffix177 6 = bucket177 := by decide +kernel
theorem close177 (v : List Int) (hv : v ∈ dfaShardWords suffix177 6) : ClosedSkeleton12 v := by
  rw [cov177] at hv
  simp only [bucket177,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k177_0
  · exact hv.symm ▸ k177_1
  · exact hv.symm ▸ k177_2
  · exact hv.symm ▸ k177_3
  · exact hv.symm ▸ k177_4
  · exact hv.symm ▸ k177_5
  · exact hv.symm ▸ k177_6
  · exact hv.symm ▸ k177_7
  · exact hv.symm ▸ k177_8
  · exact hv.symm ▸ k177_9
  · exact hv.symm ▸ k177_10
  · exact hv.symm ▸ k177_11
#print axioms close177
end AK3.Cost13.Batch
