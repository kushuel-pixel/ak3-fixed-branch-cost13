import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix463 : List Int := [1,-6,-1,6,6,1]
private def w463_0 : List Int := [6,-1,-1,-6,1,1,1,-6,-1,6,6,1]
private theorem k463_0 : ClosedSkeleton12 w463_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w463_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w463_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w463_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w463_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w463_0 28 (by decide +kernel))
private def w463_1 : List Int := [-6,-1,-6,-1,-6,1,1,-6,-1,6,6,1]
private theorem k463_1 : ClosedSkeleton12 w463_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w463_2 : List Int := [-1,6,1,1,-6,1,1,-6,-1,6,6,1]
private theorem k463_2 : ClosedSkeleton12 w463_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w463_3 : List Int := [1,6,1,1,6,1,1,-6,-1,6,6,1]
private theorem k463_3 : ClosedSkeleton12 w463_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w463_4 : List Int := [6,1,6,1,6,1,1,-6,-1,6,6,1]
private theorem k463_4 : ClosedSkeleton12 w463_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w463_5 : List Int := [-6,1,1,1,1,-6,1,-6,-1,6,6,1]
private theorem k463_5 : ClosedSkeleton12 w463_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w463_6 : List Int := [1,1,-6,1,1,-6,1,-6,-1,6,6,1]
private theorem k463_6 : ClosedSkeleton12 w463_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w463_7 : List Int := [-6,1,-6,-6,-1,6,1,-6,-1,6,6,1]
private theorem k463_7 : ClosedSkeleton12 w463_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w463_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w463_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w463_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w463_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w463_7 28 (by decide +kernel))
private def w463_8 : List Int := [-1,-6,-1,6,-1,6,1,-6,-1,6,6,1]
private theorem k463_8 : ClosedSkeleton12 w463_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w463_9 : List Int := [-6,1,-6,-6,1,6,1,-6,-1,6,6,1]
private theorem k463_9 : ClosedSkeleton12 w463_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w463_10 : List Int := [-1,-6,-1,6,1,6,1,-6,-1,6,6,1]
private theorem k463_10 : ClosedSkeleton12 w463_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w463_11 : List Int := [6,6,-1,-1,6,6,1,-6,-1,6,6,1]
private theorem k463_11 : ClosedSkeleton12 w463_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w463_12 : List Int := [-1,6,6,-1,6,6,1,-6,-1,6,6,1]
private theorem k463_12 : ClosedSkeleton12 w463_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket463 : List (List Int) := [w463_0,w463_1,w463_2,w463_3,w463_4,w463_5,w463_6,w463_7,w463_8,w463_9,w463_10,w463_11,w463_12]
private theorem cov463 : dfaShardWords suffix463 6 = bucket463 := by decide +kernel
theorem close463 (v : List Int) (hv : v ∈ dfaShardWords suffix463 6) : ClosedSkeleton12 v := by
  rw [cov463] at hv
  simp only [bucket463,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k463_0
  · exact hv.symm ▸ k463_1
  · exact hv.symm ▸ k463_2
  · exact hv.symm ▸ k463_3
  · exact hv.symm ▸ k463_4
  · exact hv.symm ▸ k463_5
  · exact hv.symm ▸ k463_6
  · exact hv.symm ▸ k463_7
  · exact hv.symm ▸ k463_8
  · exact hv.symm ▸ k463_9
  · exact hv.symm ▸ k463_10
  · exact hv.symm ▸ k463_11
  · exact hv.symm ▸ k463_12
#print axioms close463
end AK3.Cost13.Batch
