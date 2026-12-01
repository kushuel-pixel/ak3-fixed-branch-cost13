import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix307 : List Int := [-6,1,1,6,1,1]
private def w307_0 : List Int := [-6,1,6,-1,-1,-1,-6,1,1,6,1,1]
private theorem k307_0 : ClosedSkeleton12 w307_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w307_1 : List Int := [6,6,1,6,-1,-1,-6,1,1,6,1,1]
private theorem k307_1 : ClosedSkeleton12 w307_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w307_2 : List Int := [-1,-6,-1,-6,-6,-1,-6,1,1,6,1,1]
private theorem k307_2 : ClosedSkeleton12 w307_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w307_3 : List Int := [1,1,-6,-1,6,-1,-6,1,1,6,1,1]
private theorem k307_3 : ClosedSkeleton12 w307_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w307_4 : List Int := [-6,1,6,1,1,1,-6,1,1,6,1,1]
private theorem k307_4 : ClosedSkeleton12 w307_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w307_5 : List Int := [6,6,1,6,1,1,-6,1,1,6,1,1]
private theorem k307_5 : ClosedSkeleton12 w307_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w307_6 : List Int := [-1,-6,-1,-6,-6,1,-6,1,1,6,1,1]
private theorem k307_6 : ClosedSkeleton12 w307_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w307_7 : List Int := [1,1,-6,-1,6,1,-6,1,1,6,1,1]
private theorem k307_7 : ClosedSkeleton12 w307_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w307_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w307_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w307_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w307_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w307_7 28 (by decide +kernel))
private def w307_8 : List Int := [6,-1,-1,-6,-1,-6,-6,1,1,6,1,1]
private theorem k307_8 : ClosedSkeleton12 w307_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w307_9 : List Int := [-1,-6,1,1,-6,-6,-6,1,1,6,1,1]
private theorem k307_9 : ClosedSkeleton12 w307_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket307 : List (List Int) := [w307_0,w307_1,w307_2,w307_3,w307_4,w307_5,w307_6,w307_7,w307_8,w307_9]
private theorem cov307 : dfaShardWords suffix307 6 = bucket307 := by decide +kernel
theorem close307 (v : List Int) (hv : v ∈ dfaShardWords suffix307 6) : ClosedSkeleton12 v := by
  rw [cov307] at hv
  simp only [bucket307,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k307_0
  · exact hv.symm ▸ k307_1
  · exact hv.symm ▸ k307_2
  · exact hv.symm ▸ k307_3
  · exact hv.symm ▸ k307_4
  · exact hv.symm ▸ k307_5
  · exact hv.symm ▸ k307_6
  · exact hv.symm ▸ k307_7
  · exact hv.symm ▸ k307_8
  · exact hv.symm ▸ k307_9
#print axioms close307
end AK3.Cost13.Batch
