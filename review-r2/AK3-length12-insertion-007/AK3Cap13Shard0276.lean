import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix276 : List Int := [-1,6,-1,-6,1,1]
private def w276_0 : List Int := [1,6,1,6,-1,-1,-1,6,-1,-6,1,1]
private theorem k276_0 : ClosedSkeleton12 w276_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w276_1 : List Int := [6,1,6,6,-1,-1,-1,6,-1,-6,1,1]
private theorem k276_1 : ClosedSkeleton12 w276_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w276_2 : List Int := [6,6,-1,-1,-6,-1,-1,6,-1,-6,1,1]
private theorem k276_2 : ClosedSkeleton12 w276_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w276_3 : List Int := [-1,6,6,-1,-6,-1,-1,6,-1,-6,1,1]
private theorem k276_3 : ClosedSkeleton12 w276_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w276_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w276_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w276_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w276_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w276_3 28 (by decide +kernel))
private def w276_4 : List Int := [-6,-1,-1,6,6,-1,-1,6,-1,-6,1,1]
private theorem k276_4 : ClosedSkeleton12 w276_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w276_5 : List Int := [6,6,-1,-6,-1,-6,-1,6,-1,-6,1,1]
private theorem k276_5 : ClosedSkeleton12 w276_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w276_6 : List Int := [-6,-1,-6,1,1,-6,-1,6,-1,-6,1,1]
private theorem k276_6 : ClosedSkeleton12 w276_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w276_7 : List Int := [-1,-1,6,-1,-6,-6,-1,6,-1,-6,1,1]
private theorem k276_7 : ClosedSkeleton12 w276_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w276_8 : List Int := [6,1,6,-1,-1,6,-1,6,-1,-6,1,1]
private theorem k276_8 : ClosedSkeleton12 w276_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w276_9 : List Int := [-6,-6,1,6,1,6,-1,6,-1,-6,1,1]
private theorem k276_9 : ClosedSkeleton12 w276_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w276_10 : List Int := [1,1,6,-1,6,6,-1,6,-1,-6,1,1]
private theorem k276_10 : ClosedSkeleton12 w276_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w276_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w276_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w276_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w276_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w276_10 28 (by decide +kernel))
def bucket276 : List (List Int) := [w276_0,w276_1,w276_2,w276_3,w276_4,w276_5,w276_6,w276_7,w276_8,w276_9,w276_10]
private theorem cov276 : dfaShardWords suffix276 6 = bucket276 := by decide +kernel
theorem close276 (v : List Int) (hv : v ∈ dfaShardWords suffix276 6) : ClosedSkeleton12 v := by
  rw [cov276] at hv
  simp only [bucket276,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k276_0
  · exact hv.symm ▸ k276_1
  · exact hv.symm ▸ k276_2
  · exact hv.symm ▸ k276_3
  · exact hv.symm ▸ k276_4
  · exact hv.symm ▸ k276_5
  · exact hv.symm ▸ k276_6
  · exact hv.symm ▸ k276_7
  · exact hv.symm ▸ k276_8
  · exact hv.symm ▸ k276_9
  · exact hv.symm ▸ k276_10
#print axioms close276
end AK3.Cost13.Batch
