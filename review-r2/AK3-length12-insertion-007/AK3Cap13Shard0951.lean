import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix951 : List Int := [-1,6,-1,6,6,6]
private def w951_0 : List Int := [-6,-1,-1,-1,-1,-1,-1,6,-1,6,6,6]
private theorem k951_0 : ClosedSkeleton12 w951_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w951_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w951_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w951_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w951_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w951_0 28 (by decide +kernel))
private def w951_1 : List Int := [-1,-1,-1,-1,-6,-1,-1,6,-1,6,6,6]
private theorem k951_1 : ClosedSkeleton12 w951_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w951_2 : List Int := [-6,1,6,-1,-1,-6,-1,6,-1,6,6,6]
private theorem k951_2 : ClosedSkeleton12 w951_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w951_3 : List Int := [6,6,1,6,-1,-6,-1,6,-1,6,6,6]
private theorem k951_3 : ClosedSkeleton12 w951_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w951_4 : List Int := [-6,1,6,1,1,-6,-1,6,-1,6,6,6]
private theorem k951_4 : ClosedSkeleton12 w951_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w951_5 : List Int := [6,6,1,6,1,-6,-1,6,-1,6,6,6]
private theorem k951_5 : ClosedSkeleton12 w951_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w951_6 : List Int := [-1,-6,-1,-6,-6,-6,-1,6,-1,6,6,6]
private theorem k951_6 : ClosedSkeleton12 w951_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w951_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w951_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w951_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w951_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w951_6 28 (by decide +kernel))
private def w951_7 : List Int := [-6,-6,1,-6,-1,6,-1,6,-1,6,6,6]
private theorem k951_7 : ClosedSkeleton12 w951_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w951_8 : List Int := [6,1,-6,1,1,6,-1,6,-1,6,6,6]
private theorem k951_8 : ClosedSkeleton12 w951_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w951_9 : List Int := [-1,-6,-1,6,6,6,-1,6,-1,6,6,6]
private theorem k951_9 : ClosedSkeleton12 w951_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket951 : List (List Int) := [w951_0,w951_1,w951_2,w951_3,w951_4,w951_5,w951_6,w951_7,w951_8,w951_9]
private theorem cov951 : dfaShardWords suffix951 6 = bucket951 := by decide +kernel
theorem close951 (v : List Int) (hv : v ∈ dfaShardWords suffix951 6) : ClosedSkeleton12 v := by
  rw [cov951] at hv
  simp only [bucket951,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k951_0
  · exact hv.symm ▸ k951_1
  · exact hv.symm ▸ k951_2
  · exact hv.symm ▸ k951_3
  · exact hv.symm ▸ k951_4
  · exact hv.symm ▸ k951_5
  · exact hv.symm ▸ k951_6
  · exact hv.symm ▸ k951_7
  · exact hv.symm ▸ k951_8
  · exact hv.symm ▸ k951_9
#print axioms close951
end AK3.Cost13.Batch
