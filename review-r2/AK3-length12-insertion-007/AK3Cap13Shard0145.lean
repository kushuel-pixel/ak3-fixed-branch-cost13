import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix145 : List Int := [-6,1,1,-6,-6,-1]
private def w145_0 : List Int := [-6,1,-6,-6,-1,-1,-6,1,1,-6,-6,-1]
private theorem k145_0 : ClosedSkeleton12 w145_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w145_1 : List Int := [-1,-6,-1,6,-1,-1,-6,1,1,-6,-6,-1]
private theorem k145_1 : ClosedSkeleton12 w145_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w145_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w145_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w145_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w145_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w145_1 28 (by decide +kernel))
private def w145_2 : List Int := [-6,-1,-1,-6,-6,-1,-6,1,1,-6,-6,-1]
private theorem k145_2 : ClosedSkeleton12 w145_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w145_3 : List Int := [6,6,-1,-1,6,-1,-6,1,1,-6,-6,-1]
private theorem k145_3 : ClosedSkeleton12 w145_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w145_4 : List Int := [-1,6,6,-1,6,-1,-6,1,1,-6,-6,-1]
private theorem k145_4 : ClosedSkeleton12 w145_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w145_5 : List Int := [-6,1,-6,-6,1,1,-6,1,1,-6,-6,-1]
private theorem k145_5 : ClosedSkeleton12 w145_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w145_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w145_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w145_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w145_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w145_5 28 (by decide +kernel))
private def w145_6 : List Int := [-1,-6,-1,6,1,1,-6,1,1,-6,-6,-1]
private theorem k145_6 : ClosedSkeleton12 w145_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w145_7 : List Int := [-6,-1,-1,-6,-6,1,-6,1,1,-6,-6,-1]
private theorem k145_7 : ClosedSkeleton12 w145_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w145_8 : List Int := [6,6,-1,-1,6,1,-6,1,1,-6,-6,-1]
private theorem k145_8 : ClosedSkeleton12 w145_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w145_9 : List Int := [-1,6,6,-1,6,1,-6,1,1,-6,-6,-1]
private theorem k145_9 : ClosedSkeleton12 w145_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w145_10 : List Int := [-6,-6,1,-6,-1,-6,-6,1,1,-6,-6,-1]
private theorem k145_10 : ClosedSkeleton12 w145_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w145_11 : List Int := [6,1,-6,1,1,-6,-6,1,1,-6,-6,-1]
private theorem k145_11 : ClosedSkeleton12 w145_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w145_12 : List Int := [1,1,-6,-1,-6,-6,-6,1,1,-6,-6,-1]
private theorem k145_12 : ClosedSkeleton12 w145_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket145 : List (List Int) := [w145_0,w145_1,w145_2,w145_3,w145_4,w145_5,w145_6,w145_7,w145_8,w145_9,w145_10,w145_11,w145_12]
private theorem cov145 : dfaShardWords suffix145 6 = bucket145 := by decide +kernel
theorem close145 (v : List Int) (hv : v ∈ dfaShardWords suffix145 6) : ClosedSkeleton12 v := by
  rw [cov145] at hv
  simp only [bucket145,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k145_0
  · exact hv.symm ▸ k145_1
  · exact hv.symm ▸ k145_2
  · exact hv.symm ▸ k145_3
  · exact hv.symm ▸ k145_4
  · exact hv.symm ▸ k145_5
  · exact hv.symm ▸ k145_6
  · exact hv.symm ▸ k145_7
  · exact hv.symm ▸ k145_8
  · exact hv.symm ▸ k145_9
  · exact hv.symm ▸ k145_10
  · exact hv.symm ▸ k145_11
  · exact hv.symm ▸ k145_12
#print axioms close145
end AK3.Cost13.Batch
