import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix707 : List Int := [-6,-6,-1,-6,-6,-6]
private def w707_0 : List Int := [1,1,6,6,-1,-1,-6,-6,-1,-6,-6,-6]
private theorem k707_0 : ClosedSkeleton12 w707_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w707_1 : List Int := [-6,1,6,-1,-6,-1,-6,-6,-1,-6,-6,-6]
private theorem k707_1 : ClosedSkeleton12 w707_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w707_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w707_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w707_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w707_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w707_1 28 (by decide +kernel))
private def w707_2 : List Int := [-6,1,6,1,-6,-1,-6,-6,-1,-6,-6,-6]
private theorem k707_2 : ClosedSkeleton12 w707_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w707_3 : List Int := [6,1,-6,-1,6,-1,-6,-6,-1,-6,-6,-6]
private theorem k707_3 : ClosedSkeleton12 w707_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w707_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w707_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w707_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w707_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w707_3 28 (by decide +kernel))
private def w707_4 : List Int := [-1,-6,-6,-6,-6,1,-6,-6,-1,-6,-6,-6]
private theorem k707_4 : ClosedSkeleton12 w707_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w707_5 : List Int := [1,-6,-1,6,-1,-6,-6,-6,-1,-6,-6,-6]
private theorem k707_5 : ClosedSkeleton12 w707_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w707_6 : List Int := [1,-6,1,6,-1,-6,-6,-6,-1,-6,-6,-6]
private theorem k707_6 : ClosedSkeleton12 w707_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w707_7 : List Int := [-6,-1,-6,-6,1,-6,-6,-6,-1,-6,-6,-6]
private theorem k707_7 : ClosedSkeleton12 w707_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket707 : List (List Int) := [w707_0,w707_1,w707_2,w707_3,w707_4,w707_5,w707_6,w707_7]
private theorem cov707 : dfaShardWords suffix707 6 = bucket707 := by decide +kernel
theorem close707 (v : List Int) (hv : v ∈ dfaShardWords suffix707 6) : ClosedSkeleton12 v := by
  rw [cov707] at hv
  simp only [bucket707,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k707_0
  · exact hv.symm ▸ k707_1
  · exact hv.symm ▸ k707_2
  · exact hv.symm ▸ k707_3
  · exact hv.symm ▸ k707_4
  · exact hv.symm ▸ k707_5
  · exact hv.symm ▸ k707_6
  · exact hv.symm ▸ k707_7
#print axioms close707
end AK3.Cost13.Batch
