import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix379 : List Int := [-6,-1,-1,-6,-6,1]
private def w379_0 : List Int := [-1,-6,1,6,-1,-1,-6,-1,-1,-6,-6,1]
private theorem k379_0 : ClosedSkeleton12 w379_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w379_1 : List Int := [-6,1,1,-6,-6,-1,-6,-1,-1,-6,-6,1]
private theorem k379_1 : ClosedSkeleton12 w379_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w379_2 : List Int := [1,1,-6,-6,-6,-1,-6,-1,-1,-6,-6,1]
private theorem k379_2 : ClosedSkeleton12 w379_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w379_3 : List Int := [6,6,1,1,6,-1,-6,-1,-1,-6,-6,1]
private theorem k379_3 : ClosedSkeleton12 w379_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w379_4 : List Int := [1,1,6,6,6,-1,-6,-1,-1,-6,-6,1]
private theorem k379_4 : ClosedSkeleton12 w379_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w379_5 : List Int := [-6,-1,-6,-6,1,1,-6,-1,-1,-6,-6,1]
private theorem k379_5 : ClosedSkeleton12 w379_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w379_6 : List Int := [-1,6,6,1,6,1,-6,-1,-1,-6,-6,1]
private theorem k379_6 : ClosedSkeleton12 w379_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w379_7 : List Int := [1,6,-1,-1,-1,-6,-6,-1,-1,-6,-6,1]
private theorem k379_7 : ClosedSkeleton12 w379_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w379_8 : List Int := [-6,-6,1,6,-1,-6,-6,-1,-1,-6,-6,1]
private theorem k379_8 : ClosedSkeleton12 w379_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w379_9 : List Int := [1,6,1,1,1,-6,-6,-1,-1,-6,-6,1]
private theorem k379_9 : ClosedSkeleton12 w379_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w379_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w379_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w379_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w379_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w379_9 28 (by decide +kernel))
private def w379_10 : List Int := [6,1,6,1,1,-6,-6,-1,-1,-6,-6,1]
private theorem k379_10 : ClosedSkeleton12 w379_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w379_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w379_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w379_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w379_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w379_10 28 (by decide +kernel))
private def w379_11 : List Int := [-1,-1,-6,-1,-6,-6,-6,-1,-1,-6,-6,1]
private theorem k379_11 : ClosedSkeleton12 w379_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w379_12 : List Int := [-1,-1,-6,1,-6,-6,-6,-1,-1,-6,-6,1]
private theorem k379_12 : ClosedSkeleton12 w379_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket379 : List (List Int) := [w379_0,w379_1,w379_2,w379_3,w379_4,w379_5,w379_6,w379_7,w379_8,w379_9,w379_10,w379_11,w379_12]
private theorem cov379 : dfaShardWords suffix379 6 = bucket379 := by decide +kernel
theorem close379 (v : List Int) (hv : v ∈ dfaShardWords suffix379 6) : ClosedSkeleton12 v := by
  rw [cov379] at hv
  simp only [bucket379,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k379_0
  · exact hv.symm ▸ k379_1
  · exact hv.symm ▸ k379_2
  · exact hv.symm ▸ k379_3
  · exact hv.symm ▸ k379_4
  · exact hv.symm ▸ k379_5
  · exact hv.symm ▸ k379_6
  · exact hv.symm ▸ k379_7
  · exact hv.symm ▸ k379_8
  · exact hv.symm ▸ k379_9
  · exact hv.symm ▸ k379_10
  · exact hv.symm ▸ k379_11
  · exact hv.symm ▸ k379_12
#print axioms close379
end AK3.Cost13.Batch
