import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix403 : List Int := [1,-6,-6,-6,-6,1]
private def w403_0 : List Int := [-6,-1,-1,-6,-1,-6,1,-6,-6,-6,-6,1]
private theorem k403_0 : ClosedSkeleton12 w403_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w403_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w403_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w403_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w403_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w403_0 28 (by decide +kernel))
private def w403_1 : List Int := [6,-1,-1,-6,1,-6,1,-6,-6,-6,-6,1]
private theorem k403_1 : ClosedSkeleton12 w403_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w403_2 : List Int := [-6,-1,-6,-1,-6,-6,1,-6,-6,-6,-6,1]
private theorem k403_2 : ClosedSkeleton12 w403_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w403_3 : List Int := [-1,6,1,1,-6,-6,1,-6,-6,-6,-6,1]
private theorem k403_3 : ClosedSkeleton12 w403_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w403_4 : List Int := [-6,1,1,-6,-1,6,1,-6,-6,-6,-6,1]
private theorem k403_4 : ClosedSkeleton12 w403_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w403_5 : List Int := [1,1,-6,-6,-1,6,1,-6,-6,-6,-6,1]
private theorem k403_5 : ClosedSkeleton12 w403_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w403_6 : List Int := [-1,-6,-6,1,1,6,1,-6,-6,-6,-6,1]
private theorem k403_6 : ClosedSkeleton12 w403_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w403_7 : List Int := [-6,1,-6,-1,6,6,1,-6,-6,-6,-6,1]
private theorem k403_7 : ClosedSkeleton12 w403_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w403_8 : List Int := [6,1,-6,1,6,6,1,-6,-6,-6,-6,1]
private theorem k403_8 : ClosedSkeleton12 w403_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket403 : List (List Int) := [w403_0,w403_1,w403_2,w403_3,w403_4,w403_5,w403_6,w403_7,w403_8]
private theorem cov403 : dfaShardWords suffix403 6 = bucket403 := by decide +kernel
theorem close403 (v : List Int) (hv : v ∈ dfaShardWords suffix403 6) : ClosedSkeleton12 v := by
  rw [cov403] at hv
  simp only [bucket403,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k403_0
  · exact hv.symm ▸ k403_1
  · exact hv.symm ▸ k403_2
  · exact hv.symm ▸ k403_3
  · exact hv.symm ▸ k403_4
  · exact hv.symm ▸ k403_5
  · exact hv.symm ▸ k403_6
  · exact hv.symm ▸ k403_7
  · exact hv.symm ▸ k403_8
#print axioms close403
end AK3.Cost13.Batch
