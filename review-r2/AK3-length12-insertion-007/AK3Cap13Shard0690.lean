import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix690 : List Int := [-1,-6,-6,1,-6,-6]
private def w690_0 : List Int := [6,1,-6,-1,-1,-1,-1,-6,-6,1,-6,-6]
private theorem k690_0 : ClosedSkeleton12 w690_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w690_1 : List Int := [6,6,1,-6,-1,-1,-1,-6,-6,1,-6,-6]
private theorem k690_1 : ClosedSkeleton12 w690_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w690_2 : List Int := [1,1,6,-1,-6,-1,-1,-6,-6,1,-6,-6]
private theorem k690_2 : ClosedSkeleton12 w690_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w690_3 : List Int := [1,6,-1,-6,-6,-1,-1,-6,-6,1,-6,-6]
private theorem k690_3 : ClosedSkeleton12 w690_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w690_4 : List Int := [-1,-1,6,-1,6,-1,-1,-6,-6,1,-6,-6]
private theorem k690_4 : ClosedSkeleton12 w690_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w690_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w690_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w690_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w690_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w690_4 28 (by decide +kernel))
private def w690_5 : List Int := [-1,6,-1,6,6,-1,-1,-6,-6,1,-6,-6]
private theorem k690_5 : ClosedSkeleton12 w690_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w690_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w690_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w690_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w690_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w690_5 28 (by decide +kernel))
private def w690_6 : List Int := [6,1,1,-6,-1,-6,-1,-6,-6,1,-6,-6]
private theorem k690_6 : ClosedSkeleton12 w690_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w690_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w690_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w690_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w690_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w690_6 28 (by decide +kernel))
private def w690_7 : List Int := [6,1,1,6,-1,-6,-1,-6,-6,1,-6,-6]
private theorem k690_7 : ClosedSkeleton12 w690_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w690_8 : List Int := [6,6,6,6,1,-6,-1,-6,-6,1,-6,-6]
private theorem k690_8 : ClosedSkeleton12 w690_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w690_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w690_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w690_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w690_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w690_8 28 (by decide +kernel))
private def w690_9 : List Int := [1,6,-1,-1,-6,-6,-1,-6,-6,1,-6,-6]
private theorem k690_9 : ClosedSkeleton12 w690_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w690_10 : List Int := [1,-6,-6,-1,-1,6,-1,-6,-6,1,-6,-6]
private theorem k690_10 : ClosedSkeleton12 w690_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w690_11 : List Int := [-1,-1,-6,-6,1,6,-1,-6,-6,1,-6,-6]
private theorem k690_11 : ClosedSkeleton12 w690_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w690_12 : List Int := [6,-1,-6,-1,6,6,-1,-6,-6,1,-6,-6]
private theorem k690_12 : ClosedSkeleton12 w690_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w690_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w690_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w690_12 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w690_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w690_12 28 (by decide +kernel))
private def w690_13 : List Int := [6,-1,6,-1,6,6,-1,-6,-6,1,-6,-6]
private theorem k690_13 : ClosedSkeleton12 w690_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket690 : List (List Int) := [w690_0,w690_1,w690_2,w690_3,w690_4,w690_5,w690_6,w690_7,w690_8,w690_9,w690_10,w690_11,w690_12,w690_13]
private theorem cov690 : dfaShardWords suffix690 6 = bucket690 := by decide +kernel
theorem close690 (v : List Int) (hv : v ∈ dfaShardWords suffix690 6) : ClosedSkeleton12 v := by
  rw [cov690] at hv
  simp only [bucket690,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k690_0
  · exact hv.symm ▸ k690_1
  · exact hv.symm ▸ k690_2
  · exact hv.symm ▸ k690_3
  · exact hv.symm ▸ k690_4
  · exact hv.symm ▸ k690_5
  · exact hv.symm ▸ k690_6
  · exact hv.symm ▸ k690_7
  · exact hv.symm ▸ k690_8
  · exact hv.symm ▸ k690_9
  · exact hv.symm ▸ k690_10
  · exact hv.symm ▸ k690_11
  · exact hv.symm ▸ k690_12
  · exact hv.symm ▸ k690_13
#print axioms close690
end AK3.Cost13.Batch
