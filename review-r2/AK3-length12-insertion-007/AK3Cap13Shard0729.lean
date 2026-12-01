import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix729 : List Int := [-1,-1,-1,-1,-1,6]
private def w729_0 : List Int := [-6,-6,-6,-6,-1,-1,-1,-1,-1,-1,-1,6]
private theorem k729_0 : ClosedSkeleton12 w729_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w729_1 : List Int := [-1,-6,-6,-6,-6,-1,-1,-1,-1,-1,-1,6]
private theorem k729_1 : ClosedSkeleton12 w729_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w729_2 : List Int := [-6,1,-6,-6,-1,-6,-1,-1,-1,-1,-1,6]
private theorem k729_2 : ClosedSkeleton12 w729_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w729_3 : List Int := [-1,-6,-1,6,-1,-6,-1,-1,-1,-1,-1,6]
private theorem k729_3 : ClosedSkeleton12 w729_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w729_4 : List Int := [-6,1,-6,-6,1,-6,-1,-1,-1,-1,-1,6]
private theorem k729_4 : ClosedSkeleton12 w729_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w729_5 : List Int := [-1,-6,-1,6,1,-6,-1,-1,-1,-1,-1,6]
private theorem k729_5 : ClosedSkeleton12 w729_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w729_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w729_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w729_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w729_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w729_5 28 (by decide +kernel))
private def w729_6 : List Int := [-6,-1,-1,-6,-6,-6,-1,-1,-1,-1,-1,6]
private theorem k729_6 : ClosedSkeleton12 w729_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w729_7 : List Int := [1,6,1,6,-1,6,-1,-1,-1,-1,-1,6]
private theorem k729_7 : ClosedSkeleton12 w729_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w729_8 : List Int := [6,1,6,6,-1,6,-1,-1,-1,-1,-1,6]
private theorem k729_8 : ClosedSkeleton12 w729_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w729_9 : List Int := [-1,6,-1,-6,1,6,-1,-1,-1,-1,-1,6]
private theorem k729_9 : ClosedSkeleton12 w729_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w729_10 : List Int := [1,6,-1,6,1,6,-1,-1,-1,-1,-1,6]
private theorem k729_10 : ClosedSkeleton12 w729_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w729_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w729_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w729_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w729_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w729_10 28 (by decide +kernel))
private def w729_11 : List Int := [-6,-1,-1,6,6,6,-1,-1,-1,-1,-1,6]
private theorem k729_11 : ClosedSkeleton12 w729_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket729 : List (List Int) := [w729_0,w729_1,w729_2,w729_3,w729_4,w729_5,w729_6,w729_7,w729_8,w729_9,w729_10,w729_11]
private theorem cov729 : dfaShardWords suffix729 6 = bucket729 := by decide +kernel
theorem close729 (v : List Int) (hv : v ∈ dfaShardWords suffix729 6) : ClosedSkeleton12 v := by
  rw [cov729] at hv
  simp only [bucket729,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k729_0
  · exact hv.symm ▸ k729_1
  · exact hv.symm ▸ k729_2
  · exact hv.symm ▸ k729_3
  · exact hv.symm ▸ k729_4
  · exact hv.symm ▸ k729_5
  · exact hv.symm ▸ k729_6
  · exact hv.symm ▸ k729_7
  · exact hv.symm ▸ k729_8
  · exact hv.symm ▸ k729_9
  · exact hv.symm ▸ k729_10
  · exact hv.symm ▸ k729_11
#print axioms close729
end AK3.Cost13.Batch
