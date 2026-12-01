import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix584 : List Int := [-6,-6,-6,1,1,-6]
private def w584_0 : List Int := [6,6,-1,-6,-1,-1,-6,-6,-6,1,1,-6]
private theorem k584_0 : ClosedSkeleton12 w584_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w584_1 : List Int := [-1,-1,6,-1,-6,-1,-6,-6,-6,1,1,-6]
private theorem k584_1 : ClosedSkeleton12 w584_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w584_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w584_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w584_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w584_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w584_1 28 (by decide +kernel))
private def w584_2 : List Int := [1,6,-1,6,6,-1,-6,-6,-6,1,1,-6]
private theorem k584_2 : ClosedSkeleton12 w584_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w584_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w584_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w584_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w584_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w584_2 28 (by decide +kernel))
private def w584_3 : List Int := [-1,6,1,1,1,1,-6,-6,-6,1,1,-6]
private theorem k584_3 : ClosedSkeleton12 w584_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w584_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w584_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w584_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w584_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w584_3 28 (by decide +kernel))
private def w584_4 : List Int := [-6,-6,-6,-1,6,1,-6,-6,-6,1,1,-6]
private theorem k584_4 : ClosedSkeleton12 w584_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w584_5 : List Int := [6,6,6,-1,6,1,-6,-6,-6,1,1,-6]
private theorem k584_5 : ClosedSkeleton12 w584_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w584_6 : List Int := [-1,-6,-6,-1,-1,-6,-6,-6,-6,1,1,-6]
private theorem k584_6 : ClosedSkeleton12 w584_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w584_7 : List Int := [-6,1,1,-6,1,-6,-6,-6,-6,1,1,-6]
private theorem k584_7 : ClosedSkeleton12 w584_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w584_8 : List Int := [1,1,-6,-6,1,-6,-6,-6,-6,1,1,-6]
private theorem k584_8 : ClosedSkeleton12 w584_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w584_9 : List Int := [-1,6,-1,-1,-6,-6,-6,-6,-6,1,1,-6]
private theorem k584_9 : ClosedSkeleton12 w584_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w584_10 : List Int := [-6,-1,-6,1,-6,-6,-6,-6,-6,1,1,-6]
private theorem k584_10 : ClosedSkeleton12 w584_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket584 : List (List Int) := [w584_0,w584_1,w584_2,w584_3,w584_4,w584_5,w584_6,w584_7,w584_8,w584_9,w584_10]
private theorem cov584 : dfaShardWords suffix584 6 = bucket584 := by decide +kernel
theorem close584 (v : List Int) (hv : v ∈ dfaShardWords suffix584 6) : ClosedSkeleton12 v := by
  rw [cov584] at hv
  simp only [bucket584,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k584_0
  · exact hv.symm ▸ k584_1
  · exact hv.symm ▸ k584_2
  · exact hv.symm ▸ k584_3
  · exact hv.symm ▸ k584_4
  · exact hv.symm ▸ k584_5
  · exact hv.symm ▸ k584_6
  · exact hv.symm ▸ k584_7
  · exact hv.symm ▸ k584_8
  · exact hv.symm ▸ k584_9
  · exact hv.symm ▸ k584_10
#print axioms close584
end AK3.Cost13.Batch
