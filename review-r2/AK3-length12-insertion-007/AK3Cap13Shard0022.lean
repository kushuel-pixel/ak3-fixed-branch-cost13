import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix22 : List Int := [-6,1,6,-1,-1,-1]
private def w22_0 : List Int := [-6,-1,-1,6,-1,-1,-6,1,6,-1,-1,-1]
private theorem k22_0 : ClosedSkeleton12 w22_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w22_1 : List Int := [6,1,-6,-1,-6,-1,-6,1,6,-1,-1,-1]
private theorem k22_1 : ClosedSkeleton12 w22_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w22_2 : List Int := [6,6,1,-6,-6,-1,-6,1,6,-1,-1,-1]
private theorem k22_2 : ClosedSkeleton12 w22_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w22_3 : List Int := [-1,-6,1,1,6,-1,-6,1,6,-1,-1,-1]
private theorem k22_3 : ClosedSkeleton12 w22_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w22_4 : List Int := [-6,-1,-1,6,1,1,-6,1,6,-1,-1,-1]
private theorem k22_4 : ClosedSkeleton12 w22_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w22_5 : List Int := [6,1,-6,-1,-6,1,-6,1,6,-1,-1,-1]
private theorem k22_5 : ClosedSkeleton12 w22_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w22_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w22_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w22_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w22_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w22_5 28 (by decide +kernel))
private def w22_6 : List Int := [6,6,1,-6,-6,1,-6,1,6,-1,-1,-1]
private theorem k22_6 : ClosedSkeleton12 w22_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w22_7 : List Int := [-1,-6,1,1,6,1,-6,1,6,-1,-1,-1]
private theorem k22_7 : ClosedSkeleton12 w22_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w22_8 : List Int := [1,6,1,6,-1,-6,-6,1,6,-1,-1,-1]
private theorem k22_8 : ClosedSkeleton12 w22_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w22_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w22_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w22_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w22_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w22_8 28 (by decide +kernel))
private def w22_9 : List Int := [6,1,6,6,-1,-6,-6,1,6,-1,-1,-1]
private theorem k22_9 : ClosedSkeleton12 w22_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w22_10 : List Int := [-1,6,-1,-6,1,-6,-6,1,6,-1,-1,-1]
private theorem k22_10 : ClosedSkeleton12 w22_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w22_11 : List Int := [1,6,-1,6,1,-6,-6,1,6,-1,-1,-1]
private theorem k22_11 : ClosedSkeleton12 w22_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w22_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w22_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w22_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w22_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w22_11 28 (by decide +kernel))
private def w22_12 : List Int := [6,6,-1,-1,-6,-6,-6,1,6,-1,-1,-1]
private theorem k22_12 : ClosedSkeleton12 w22_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w22_13 : List Int := [-1,6,6,-1,-6,-6,-6,1,6,-1,-1,-1]
private theorem k22_13 : ClosedSkeleton12 w22_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket22 : List (List Int) := [w22_0,w22_1,w22_2,w22_3,w22_4,w22_5,w22_6,w22_7,w22_8,w22_9,w22_10,w22_11,w22_12,w22_13]
private theorem cov22 : dfaShardWords suffix22 6 = bucket22 := by decide +kernel
theorem close22 (v : List Int) (hv : v ∈ dfaShardWords suffix22 6) : ClosedSkeleton12 v := by
  rw [cov22] at hv
  simp only [bucket22,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k22_0
  · exact hv.symm ▸ k22_1
  · exact hv.symm ▸ k22_2
  · exact hv.symm ▸ k22_3
  · exact hv.symm ▸ k22_4
  · exact hv.symm ▸ k22_5
  · exact hv.symm ▸ k22_6
  · exact hv.symm ▸ k22_7
  · exact hv.symm ▸ k22_8
  · exact hv.symm ▸ k22_9
  · exact hv.symm ▸ k22_10
  · exact hv.symm ▸ k22_11
  · exact hv.symm ▸ k22_12
  · exact hv.symm ▸ k22_13
#print axioms close22
end AK3.Cost13.Batch
