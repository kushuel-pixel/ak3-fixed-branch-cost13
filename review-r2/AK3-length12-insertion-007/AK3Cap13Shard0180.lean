import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix180 : List Int := [-1,-1,6,-1,6,-1]
private def w180_0 : List Int := [6,-1,-1,-6,-1,-1,-1,-1,6,-1,6,-1]
private theorem k180_0 : ClosedSkeleton12 w180_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w180_1 : List Int := [-1,-6,1,1,-6,-1,-1,-1,6,-1,6,-1]
private theorem k180_1 : ClosedSkeleton12 w180_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w180_2 : List Int := [-6,1,6,-1,6,-1,-1,-1,6,-1,6,-1]
private theorem k180_2 : ClosedSkeleton12 w180_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w180_3 : List Int := [-6,1,6,1,6,-1,-1,-1,6,-1,6,-1]
private theorem k180_3 : ClosedSkeleton12 w180_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w180_4 : List Int := [6,6,1,6,6,-1,-1,-1,6,-1,6,-1]
private theorem k180_4 : ClosedSkeleton12 w180_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w180_5 : List Int := [-6,-1,6,6,-1,-6,-1,-1,6,-1,6,-1]
private theorem k180_5 : ClosedSkeleton12 w180_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w180_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w180_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w180_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w180_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w180_5 28 (by decide +kernel))
private def w180_6 : List Int := [1,1,6,1,1,-6,-1,-1,6,-1,6,-1]
private theorem k180_6 : ClosedSkeleton12 w180_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w180_7 : List Int := [-1,6,1,-6,1,-6,-1,-1,6,-1,6,-1]
private theorem k180_7 : ClosedSkeleton12 w180_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w180_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w180_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w180_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w180_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w180_7 28 (by decide +kernel))
private def w180_8 : List Int := [-1,6,1,6,1,-6,-1,-1,6,-1,6,-1]
private theorem k180_8 : ClosedSkeleton12 w180_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w180_9 : List Int := [1,-6,-6,-1,-6,-6,-1,-1,6,-1,6,-1]
private theorem k180_9 : ClosedSkeleton12 w180_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w180_10 : List Int := [1,-6,-1,-6,-1,6,-1,-1,6,-1,6,-1]
private theorem k180_10 : ClosedSkeleton12 w180_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w180_11 : List Int := [1,-6,1,-6,-1,6,-1,-1,6,-1,6,-1]
private theorem k180_11 : ClosedSkeleton12 w180_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w180_12 : List Int := [-1,-1,6,1,1,6,-1,-1,6,-1,6,-1]
private theorem k180_12 : ClosedSkeleton12 w180_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w180_13 : List Int := [6,1,-6,-6,1,6,-1,-1,6,-1,6,-1]
private theorem k180_13 : ClosedSkeleton12 w180_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w180_14 : List Int := [-1,-6,-6,-1,6,6,-1,-1,6,-1,6,-1]
private theorem k180_14 : ClosedSkeleton12 w180_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket180 : List (List Int) := [w180_0,w180_1,w180_2,w180_3,w180_4,w180_5,w180_6,w180_7,w180_8,w180_9,w180_10,w180_11,w180_12,w180_13,w180_14]
private theorem cov180 : dfaShardWords suffix180 6 = bucket180 := by decide +kernel
theorem close180 (v : List Int) (hv : v ∈ dfaShardWords suffix180 6) : ClosedSkeleton12 v := by
  rw [cov180] at hv
  simp only [bucket180,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k180_0
  · exact hv.symm ▸ k180_1
  · exact hv.symm ▸ k180_2
  · exact hv.symm ▸ k180_3
  · exact hv.symm ▸ k180_4
  · exact hv.symm ▸ k180_5
  · exact hv.symm ▸ k180_6
  · exact hv.symm ▸ k180_7
  · exact hv.symm ▸ k180_8
  · exact hv.symm ▸ k180_9
  · exact hv.symm ▸ k180_10
  · exact hv.symm ▸ k180_11
  · exact hv.symm ▸ k180_12
  · exact hv.symm ▸ k180_13
  · exact hv.symm ▸ k180_14
#print axioms close180
end AK3.Cost13.Batch
