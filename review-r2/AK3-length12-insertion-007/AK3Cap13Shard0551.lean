import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix551 : List Int := [6,1,1,6,-1,-6]
private def w551_0 : List Int := [6,-1,-1,-6,-1,-1,6,1,1,6,-1,-6]
private theorem k551_0 : ClosedSkeleton12 w551_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w551_1 : List Int := [-1,-6,1,1,-6,-1,6,1,1,6,-1,-6]
private theorem k551_1 : ClosedSkeleton12 w551_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w551_2 : List Int := [-6,1,6,-1,6,-1,6,1,1,6,-1,-6]
private theorem k551_2 : ClosedSkeleton12 w551_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w551_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w551_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w551_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w551_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w551_2 28 (by decide +kernel))
private def w551_3 : List Int := [-6,1,6,1,6,-1,6,1,1,6,-1,-6]
private theorem k551_3 : ClosedSkeleton12 w551_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w551_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w551_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w551_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w551_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w551_3 28 (by decide +kernel))
private def w551_4 : List Int := [6,6,1,6,6,-1,6,1,1,6,-1,-6]
private theorem k551_4 : ClosedSkeleton12 w551_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w551_5 : List Int := [-6,-1,-1,-6,1,1,6,1,1,6,-1,-6]
private theorem k551_5 : ClosedSkeleton12 w551_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w551_6 : List Int := [6,-1,-6,-1,-6,1,6,1,1,6,-1,-6]
private theorem k551_6 : ClosedSkeleton12 w551_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w551_7 : List Int := [6,-1,6,-1,-6,1,6,1,1,6,-1,-6]
private theorem k551_7 : ClosedSkeleton12 w551_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w551_8 : List Int := [1,6,-1,-1,6,1,6,1,1,6,-1,-6]
private theorem k551_8 : ClosedSkeleton12 w551_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w551_9 : List Int := [-6,-6,1,6,6,1,6,1,1,6,-1,-6]
private theorem k551_9 : ClosedSkeleton12 w551_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w551_10 : List Int := [1,-6,-1,-6,-1,6,6,1,1,6,-1,-6]
private theorem k551_10 : ClosedSkeleton12 w551_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w551_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w551_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w551_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w551_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w551_10 28 (by decide +kernel))
private def w551_11 : List Int := [1,-6,1,-6,-1,6,6,1,1,6,-1,-6]
private theorem k551_11 : ClosedSkeleton12 w551_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w551_12 : List Int := [-1,-1,6,1,1,6,6,1,1,6,-1,-6]
private theorem k551_12 : ClosedSkeleton12 w551_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w551_13 : List Int := [6,1,-6,-6,1,6,6,1,1,6,-1,-6]
private theorem k551_13 : ClosedSkeleton12 w551_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w551_14 : List Int := [-1,-6,-6,-1,6,6,6,1,1,6,-1,-6]
private theorem k551_14 : ClosedSkeleton12 w551_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket551 : List (List Int) := [w551_0,w551_1,w551_2,w551_3,w551_4,w551_5,w551_6,w551_7,w551_8,w551_9,w551_10,w551_11,w551_12,w551_13,w551_14]
private theorem cov551 : dfaShardWords suffix551 6 = bucket551 := by decide +kernel
theorem close551 (v : List Int) (hv : v ∈ dfaShardWords suffix551 6) : ClosedSkeleton12 v := by
  rw [cov551] at hv
  simp only [bucket551,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k551_0
  · exact hv.symm ▸ k551_1
  · exact hv.symm ▸ k551_2
  · exact hv.symm ▸ k551_3
  · exact hv.symm ▸ k551_4
  · exact hv.symm ▸ k551_5
  · exact hv.symm ▸ k551_6
  · exact hv.symm ▸ k551_7
  · exact hv.symm ▸ k551_8
  · exact hv.symm ▸ k551_9
  · exact hv.symm ▸ k551_10
  · exact hv.symm ▸ k551_11
  · exact hv.symm ▸ k551_12
  · exact hv.symm ▸ k551_13
  · exact hv.symm ▸ k551_14
#print axioms close551
end AK3.Cost13.Batch
