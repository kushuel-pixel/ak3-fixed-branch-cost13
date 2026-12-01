import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix174 : List Int := [1,1,-6,-1,6,-1]
private def w174_0 : List Int := [-6,-1,-1,6,1,1,1,1,-6,-1,6,-1]
private theorem k174_0 : ClosedSkeleton12 w174_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w174_1 : List Int := [6,1,-6,-1,-6,1,1,1,-6,-1,6,-1]
private theorem k174_1 : ClosedSkeleton12 w174_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w174_2 : List Int := [6,6,1,-6,-6,1,1,1,-6,-1,6,-1]
private theorem k174_2 : ClosedSkeleton12 w174_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w174_3 : List Int := [-1,-6,1,1,6,1,1,1,-6,-1,6,-1]
private theorem k174_3 : ClosedSkeleton12 w174_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w174_4 : List Int := [1,6,1,6,-1,-6,1,1,-6,-1,6,-1]
private theorem k174_4 : ClosedSkeleton12 w174_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w174_5 : List Int := [6,1,6,6,-1,-6,1,1,-6,-1,6,-1]
private theorem k174_5 : ClosedSkeleton12 w174_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w174_6 : List Int := [-1,6,-1,-6,1,-6,1,1,-6,-1,6,-1]
private theorem k174_6 : ClosedSkeleton12 w174_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w174_7 : List Int := [1,6,-1,6,1,-6,1,1,-6,-1,6,-1]
private theorem k174_7 : ClosedSkeleton12 w174_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w174_8 : List Int := [6,6,-1,-1,-6,-6,1,1,-6,-1,6,-1]
private theorem k174_8 : ClosedSkeleton12 w174_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w174_9 : List Int := [-1,6,6,-1,-6,-6,1,1,-6,-1,6,-1]
private theorem k174_9 : ClosedSkeleton12 w174_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w174_10 : List Int := [-6,1,1,1,1,6,1,1,-6,-1,6,-1]
private theorem k174_10 : ClosedSkeleton12 w174_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w174_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w174_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w174_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w174_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w174_10 28 (by decide +kernel))
private def w174_11 : List Int := [1,1,-6,1,1,6,1,1,-6,-1,6,-1]
private theorem k174_11 : ClosedSkeleton12 w174_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket174 : List (List Int) := [w174_0,w174_1,w174_2,w174_3,w174_4,w174_5,w174_6,w174_7,w174_8,w174_9,w174_10,w174_11]
private theorem cov174 : dfaShardWords suffix174 6 = bucket174 := by decide +kernel
theorem close174 (v : List Int) (hv : v ∈ dfaShardWords suffix174 6) : ClosedSkeleton12 v := by
  rw [cov174] at hv
  simp only [bucket174,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k174_0
  · exact hv.symm ▸ k174_1
  · exact hv.symm ▸ k174_2
  · exact hv.symm ▸ k174_3
  · exact hv.symm ▸ k174_4
  · exact hv.symm ▸ k174_5
  · exact hv.symm ▸ k174_6
  · exact hv.symm ▸ k174_7
  · exact hv.symm ▸ k174_8
  · exact hv.symm ▸ k174_9
  · exact hv.symm ▸ k174_10
  · exact hv.symm ▸ k174_11
#print axioms close174
end AK3.Cost13.Batch
