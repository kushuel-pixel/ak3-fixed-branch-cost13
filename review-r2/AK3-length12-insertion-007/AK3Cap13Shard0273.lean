import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix273 : List Int := [-1,-6,-1,-6,1,1]
private def w273_0 : List Int := [6,1,-6,-6,-1,-1,-1,-6,-1,-6,1,1]
private theorem k273_0 : ClosedSkeleton12 w273_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w273_1 : List Int := [1,6,6,-1,-6,-1,-1,-6,-1,-6,1,1]
private theorem k273_1 : ClosedSkeleton12 w273_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w273_2 : List Int := [1,6,6,1,-6,-1,-1,-6,-1,-6,1,1]
private theorem k273_2 : ClosedSkeleton12 w273_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w273_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w273_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w273_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w273_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w273_2 28 (by decide +kernel))
private def w273_3 : List Int := [1,1,1,1,6,-1,-1,-6,-1,-6,1,1]
private theorem k273_3 : ClosedSkeleton12 w273_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w273_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w273_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w273_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w273_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w273_3 28 (by decide +kernel))
private def w273_4 : List Int := [6,1,-6,-1,-1,-6,-1,-6,-1,-6,1,1]
private theorem k273_4 : ClosedSkeleton12 w273_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w273_5 : List Int := [6,6,1,-6,-1,-6,-1,-6,-1,-6,1,1]
private theorem k273_5 : ClosedSkeleton12 w273_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w273_6 : List Int := [-6,1,-6,1,1,-6,-1,-6,-1,-6,1,1]
private theorem k273_6 : ClosedSkeleton12 w273_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w273_7 : List Int := [-6,-6,1,-6,1,-6,-1,-6,-1,-6,1,1]
private theorem k273_7 : ClosedSkeleton12 w273_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w273_8 : List Int := [1,1,6,-1,-6,-6,-1,-6,-1,-6,1,1]
private theorem k273_8 : ClosedSkeleton12 w273_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w273_9 : List Int := [1,6,-1,-6,-6,-6,-1,-6,-1,-6,1,1]
private theorem k273_9 : ClosedSkeleton12 w273_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w273_10 : List Int := [6,6,-1,-6,-1,6,-1,-6,-1,-6,1,1]
private theorem k273_10 : ClosedSkeleton12 w273_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w273_11 : List Int := [-6,-1,-6,1,1,6,-1,-6,-1,-6,1,1]
private theorem k273_11 : ClosedSkeleton12 w273_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w273_12 : List Int := [1,6,-1,6,6,6,-1,-6,-1,-6,1,1]
private theorem k273_12 : ClosedSkeleton12 w273_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket273 : List (List Int) := [w273_0,w273_1,w273_2,w273_3,w273_4,w273_5,w273_6,w273_7,w273_8,w273_9,w273_10,w273_11,w273_12]
private theorem cov273 : dfaShardWords suffix273 6 = bucket273 := by decide +kernel
theorem close273 (v : List Int) (hv : v ∈ dfaShardWords suffix273 6) : ClosedSkeleton12 v := by
  rw [cov273] at hv
  simp only [bucket273,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k273_0
  · exact hv.symm ▸ k273_1
  · exact hv.symm ▸ k273_2
  · exact hv.symm ▸ k273_3
  · exact hv.symm ▸ k273_4
  · exact hv.symm ▸ k273_5
  · exact hv.symm ▸ k273_6
  · exact hv.symm ▸ k273_7
  · exact hv.symm ▸ k273_8
  · exact hv.symm ▸ k273_9
  · exact hv.symm ▸ k273_10
  · exact hv.symm ▸ k273_11
  · exact hv.symm ▸ k273_12
#print axioms close273
end AK3.Cost13.Batch
