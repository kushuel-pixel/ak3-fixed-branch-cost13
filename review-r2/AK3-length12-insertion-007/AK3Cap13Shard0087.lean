import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix87 : List Int := [-1,6,-1,-1,-6,-1]
private def w87_0 : List Int := [-6,-6,-1,-6,-1,-1,-1,6,-1,-1,-6,-1]
private theorem k87_0 : ClosedSkeleton12 w87_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w87_1 : List Int := [-6,-6,-1,6,-1,-1,-1,6,-1,-1,-6,-1]
private theorem k87_1 : ClosedSkeleton12 w87_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w87_2 : List Int := [-1,-1,6,1,-6,-1,-1,6,-1,-1,-6,-1]
private theorem k87_2 : ClosedSkeleton12 w87_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w87_3 : List Int := [6,1,-6,-6,-6,-1,-1,6,-1,-1,-6,-1]
private theorem k87_3 : ClosedSkeleton12 w87_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w87_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w87_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w87_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w87_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w87_3 28 (by decide +kernel))
private def w87_4 : List Int := [1,6,1,6,6,-1,-1,6,-1,-1,-6,-1]
private theorem k87_4 : ClosedSkeleton12 w87_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w87_5 : List Int := [6,1,6,6,6,-1,-1,6,-1,-1,-6,-1]
private theorem k87_5 : ClosedSkeleton12 w87_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w87_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w87_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w87_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w87_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w87_5 28 (by decide +kernel))
private def w87_6 : List Int := [6,6,-1,-1,-1,-6,-1,6,-1,-1,-6,-1]
private theorem k87_6 : ClosedSkeleton12 w87_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w87_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w87_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w87_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w87_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w87_6 28 (by decide +kernel))
private def w87_7 : List Int := [-1,6,6,-1,-1,-6,-1,6,-1,-1,-6,-1]
private theorem k87_7 : ClosedSkeleton12 w87_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w87_8 : List Int := [6,6,1,1,1,-6,-1,6,-1,-1,-6,-1]
private theorem k87_8 : ClosedSkeleton12 w87_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w87_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w87_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w87_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w87_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w87_8 28 (by decide +kernel))
private def w87_9 : List Int := [1,1,6,6,1,-6,-1,6,-1,-1,-6,-1]
private theorem k87_9 : ClosedSkeleton12 w87_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w87_10 : List Int := [-6,-1,6,1,-6,-6,-1,6,-1,-1,-6,-1]
private theorem k87_10 : ClosedSkeleton12 w87_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w87_11 : List Int := [-6,1,1,6,1,6,-1,6,-1,-1,-6,-1]
private theorem k87_11 : ClosedSkeleton12 w87_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w87_12 : List Int := [-1,-6,-1,-1,6,6,-1,6,-1,-1,-6,-1]
private theorem k87_12 : ClosedSkeleton12 w87_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket87 : List (List Int) := [w87_0,w87_1,w87_2,w87_3,w87_4,w87_5,w87_6,w87_7,w87_8,w87_9,w87_10,w87_11,w87_12]
private theorem cov87 : dfaShardWords suffix87 6 = bucket87 := by decide +kernel
theorem close87 (v : List Int) (hv : v ∈ dfaShardWords suffix87 6) : ClosedSkeleton12 v := by
  rw [cov87] at hv
  simp only [bucket87,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k87_0
  · exact hv.symm ▸ k87_1
  · exact hv.symm ▸ k87_2
  · exact hv.symm ▸ k87_3
  · exact hv.symm ▸ k87_4
  · exact hv.symm ▸ k87_5
  · exact hv.symm ▸ k87_6
  · exact hv.symm ▸ k87_7
  · exact hv.symm ▸ k87_8
  · exact hv.symm ▸ k87_9
  · exact hv.symm ▸ k87_10
  · exact hv.symm ▸ k87_11
  · exact hv.symm ▸ k87_12
#print axioms close87
end AK3.Cost13.Batch
