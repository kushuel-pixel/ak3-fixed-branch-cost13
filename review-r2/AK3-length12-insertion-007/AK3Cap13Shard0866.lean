import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix866 : List Int := [6,-1,-1,6,1,6]
private def w866_0 : List Int := [6,-1,-1,6,-1,-1,6,-1,-1,6,1,6]
private theorem k866_0 : ClosedSkeleton12 w866_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w866_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w866_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w866_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w866_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w866_0 28 (by decide +kernel))
private def w866_1 : List Int := [1,-6,-1,-1,-6,-1,6,-1,-1,6,1,6]
private theorem k866_1 : ClosedSkeleton12 w866_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w866_2 : List Int := [1,-6,1,1,-6,-1,6,-1,-1,6,1,6]
private theorem k866_2 : ClosedSkeleton12 w866_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w866_3 : List Int := [-6,-1,6,-1,6,-1,6,-1,-1,6,1,6]
private theorem k866_3 : ClosedSkeleton12 w866_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w866_4 : List Int := [1,6,6,6,6,-1,6,-1,-1,6,1,6]
private theorem k866_4 : ClosedSkeleton12 w866_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w866_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w866_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w866_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w866_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w866_4 28 (by decide +kernel))
private def w866_5 : List Int := [-1,-1,-6,-6,1,1,6,-1,-1,6,1,6]
private theorem k866_5 : ClosedSkeleton12 w866_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w866_6 : List Int := [-6,1,-6,1,-6,1,6,-1,-1,6,1,6]
private theorem k866_6 : ClosedSkeleton12 w866_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w866_7 : List Int := [-6,-6,1,-6,-6,1,6,-1,-1,6,1,6]
private theorem k866_7 : ClosedSkeleton12 w866_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w866_8 : List Int := [6,-1,-6,-1,6,1,6,-1,-1,6,1,6]
private theorem k866_8 : ClosedSkeleton12 w866_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w866_9 : List Int := [6,-1,6,-1,6,1,6,-1,-1,6,1,6]
private theorem k866_9 : ClosedSkeleton12 w866_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w866_10 : List Int := [-6,-1,6,6,-1,6,6,-1,-1,6,1,6]
private theorem k866_10 : ClosedSkeleton12 w866_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w866_11 : List Int := [1,1,6,1,1,6,6,-1,-1,6,1,6]
private theorem k866_11 : ClosedSkeleton12 w866_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w866_12 : List Int := [-1,6,1,-6,1,6,6,-1,-1,6,1,6]
private theorem k866_12 : ClosedSkeleton12 w866_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w866_13 : List Int := [-1,6,1,6,1,6,6,-1,-1,6,1,6]
private theorem k866_13 : ClosedSkeleton12 w866_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket866 : List (List Int) := [w866_0,w866_1,w866_2,w866_3,w866_4,w866_5,w866_6,w866_7,w866_8,w866_9,w866_10,w866_11,w866_12,w866_13]
private theorem cov866 : dfaShardWords suffix866 6 = bucket866 := by decide +kernel
theorem close866 (v : List Int) (hv : v ∈ dfaShardWords suffix866 6) : ClosedSkeleton12 v := by
  rw [cov866] at hv
  simp only [bucket866,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k866_0
  · exact hv.symm ▸ k866_1
  · exact hv.symm ▸ k866_2
  · exact hv.symm ▸ k866_3
  · exact hv.symm ▸ k866_4
  · exact hv.symm ▸ k866_5
  · exact hv.symm ▸ k866_6
  · exact hv.symm ▸ k866_7
  · exact hv.symm ▸ k866_8
  · exact hv.symm ▸ k866_9
  · exact hv.symm ▸ k866_10
  · exact hv.symm ▸ k866_11
  · exact hv.symm ▸ k866_12
  · exact hv.symm ▸ k866_13
#print axioms close866
end AK3.Cost13.Batch
