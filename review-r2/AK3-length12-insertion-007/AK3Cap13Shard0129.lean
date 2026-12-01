import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix129 : List Int := [1,1,6,1,-6,-1]
private def w129_0 : List Int := [-6,-6,-1,-6,-6,1,1,1,6,1,-6,-1]
private theorem k129_0 : ClosedSkeleton12 w129_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w129_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w129_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w129_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w129_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w129_0 28 (by decide +kernel))
private def w129_1 : List Int := [-6,-6,-1,6,6,1,1,1,6,1,-6,-1]
private theorem k129_1 : ClosedSkeleton12 w129_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w129_2 : List Int := [1,1,-6,-1,-1,-6,1,1,6,1,-6,-1]
private theorem k129_2 : ClosedSkeleton12 w129_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w129_3 : List Int := [1,-6,-1,6,-1,6,1,1,6,1,-6,-1]
private theorem k129_3 : ClosedSkeleton12 w129_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w129_4 : List Int := [1,-6,1,6,-1,6,1,1,6,1,-6,-1]
private theorem k129_4 : ClosedSkeleton12 w129_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w129_5 : List Int := [-6,-1,-6,-6,1,6,1,1,6,1,-6,-1]
private theorem k129_5 : ClosedSkeleton12 w129_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w129_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w129_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w129_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w129_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w129_5 28 (by decide +kernel))
private def w129_6 : List Int := [-1,6,6,1,6,6,1,1,6,1,-6,-1]
private theorem k129_6 : ClosedSkeleton12 w129_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket129 : List (List Int) := [w129_0,w129_1,w129_2,w129_3,w129_4,w129_5,w129_6]
private theorem cov129 : dfaShardWords suffix129 6 = bucket129 := by decide +kernel
theorem close129 (v : List Int) (hv : v ∈ dfaShardWords suffix129 6) : ClosedSkeleton12 v := by
  rw [cov129] at hv
  simp only [bucket129,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k129_0
  · exact hv.symm ▸ k129_1
  · exact hv.symm ▸ k129_2
  · exact hv.symm ▸ k129_3
  · exact hv.symm ▸ k129_4
  · exact hv.symm ▸ k129_5
  · exact hv.symm ▸ k129_6
#print axioms close129
end AK3.Cost13.Batch
