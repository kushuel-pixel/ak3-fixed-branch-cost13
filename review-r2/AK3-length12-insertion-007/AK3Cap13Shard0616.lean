import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix616 : List Int := [-6,1,-6,-6,1,-6]
private def w616_0 : List Int := [-1,-1,-1,6,-1,-1,-6,1,-6,-6,1,-6]
private theorem k616_0 : ClosedSkeleton12 w616_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w616_1 : List Int := [1,1,1,6,-1,-1,-6,1,-6,-6,1,-6]
private theorem k616_1 : ClosedSkeleton12 w616_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w616_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w616_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w616_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w616_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w616_1 28 (by decide +kernel))
private def w616_2 : List Int := [6,-1,-6,-6,-6,-1,-6,1,-6,-6,1,-6]
private theorem k616_2 : ClosedSkeleton12 w616_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w616_3 : List Int := [6,-1,6,6,6,-1,-6,1,-6,-6,1,-6]
private theorem k616_3 : ClosedSkeleton12 w616_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w616_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w616_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w616_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w616_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w616_3 28 (by decide +kernel))
private def w616_4 : List Int := [-6,-6,-1,-6,1,1,-6,1,-6,-6,1,-6]
private theorem k616_4 : ClosedSkeleton12 w616_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w616_5 : List Int := [-6,-6,-1,6,1,1,-6,1,-6,-6,1,-6]
private theorem k616_5 : ClosedSkeleton12 w616_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w616_6 : List Int := [-6,-1,-1,-1,-6,1,-6,1,-6,-6,1,-6]
private theorem k616_6 : ClosedSkeleton12 w616_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w616_7 : List Int := [-6,1,1,1,-6,1,-6,1,-6,-6,1,-6]
private theorem k616_7 : ClosedSkeleton12 w616_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w616_8 : List Int := [1,1,-6,1,-6,1,-6,1,-6,-6,1,-6]
private theorem k616_8 : ClosedSkeleton12 w616_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w616_9 : List Int := [-1,-6,1,6,6,1,-6,1,-6,-6,1,-6]
private theorem k616_9 : ClosedSkeleton12 w616_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w616_10 : List Int := [1,-6,-6,-1,-1,-6,-6,1,-6,-6,1,-6]
private theorem k616_10 : ClosedSkeleton12 w616_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w616_11 : List Int := [-1,-1,-6,-6,1,-6,-6,1,-6,-6,1,-6]
private theorem k616_11 : ClosedSkeleton12 w616_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w616_12 : List Int := [-6,1,-6,1,-6,-6,-6,1,-6,-6,1,-6]
private theorem k616_12 : ClosedSkeleton12 w616_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w616_13 : List Int := [-6,-6,1,-6,-6,-6,-6,1,-6,-6,1,-6]
private theorem k616_13 : ClosedSkeleton12 w616_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket616 : List (List Int) := [w616_0,w616_1,w616_2,w616_3,w616_4,w616_5,w616_6,w616_7,w616_8,w616_9,w616_10,w616_11,w616_12,w616_13]
private theorem cov616 : dfaShardWords suffix616 6 = bucket616 := by decide +kernel
theorem close616 (v : List Int) (hv : v ∈ dfaShardWords suffix616 6) : ClosedSkeleton12 v := by
  rw [cov616] at hv
  simp only [bucket616,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k616_0
  · exact hv.symm ▸ k616_1
  · exact hv.symm ▸ k616_2
  · exact hv.symm ▸ k616_3
  · exact hv.symm ▸ k616_4
  · exact hv.symm ▸ k616_5
  · exact hv.symm ▸ k616_6
  · exact hv.symm ▸ k616_7
  · exact hv.symm ▸ k616_8
  · exact hv.symm ▸ k616_9
  · exact hv.symm ▸ k616_10
  · exact hv.symm ▸ k616_11
  · exact hv.symm ▸ k616_12
  · exact hv.symm ▸ k616_13
#print axioms close616
end AK3.Cost13.Batch
