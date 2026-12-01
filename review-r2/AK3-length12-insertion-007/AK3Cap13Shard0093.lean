import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix93 : List Int := [1,1,-6,-1,-6,-1]
private def w93_0 : List Int := [-1,-1,-6,-6,1,1,1,1,-6,-1,-6,-1]
private theorem k93_0 : ClosedSkeleton12 w93_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w93_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w93_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w93_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w93_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w93_0 28 (by decide +kernel))
private def w93_1 : List Int := [-6,1,-6,1,-6,1,1,1,-6,-1,-6,-1]
private theorem k93_1 : ClosedSkeleton12 w93_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w93_2 : List Int := [-6,-6,1,-6,-6,1,1,1,-6,-1,-6,-1]
private theorem k93_2 : ClosedSkeleton12 w93_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w93_3 : List Int := [6,-1,-6,-1,6,1,1,1,-6,-1,-6,-1]
private theorem k93_3 : ClosedSkeleton12 w93_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w93_4 : List Int := [6,-1,6,-1,6,1,1,1,-6,-1,-6,-1]
private theorem k93_4 : ClosedSkeleton12 w93_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w93_5 : List Int := [-1,-6,-1,-6,-1,-6,1,1,-6,-1,-6,-1]
private theorem k93_5 : ClosedSkeleton12 w93_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w93_6 : List Int := [-6,1,6,6,-1,-6,1,1,-6,-1,-6,-1]
private theorem k93_6 : ClosedSkeleton12 w93_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w93_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w93_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w93_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w93_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w93_6 28 (by decide +kernel))
private def w93_7 : List Int := [1,6,1,6,1,-6,1,1,-6,-1,-6,-1]
private theorem k93_7 : ClosedSkeleton12 w93_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w93_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w93_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w93_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w93_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w93_7 28 (by decide +kernel))
private def w93_8 : List Int := [6,1,6,6,1,-6,1,1,-6,-1,-6,-1]
private theorem k93_8 : ClosedSkeleton12 w93_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w93_9 : List Int := [-1,-6,-6,-1,-6,-6,1,1,-6,-1,-6,-1]
private theorem k93_9 : ClosedSkeleton12 w93_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w93_10 : List Int := [-6,-1,6,6,-1,6,1,1,-6,-1,-6,-1]
private theorem k93_10 : ClosedSkeleton12 w93_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w93_11 : List Int := [1,1,6,1,1,6,1,1,-6,-1,-6,-1]
private theorem k93_11 : ClosedSkeleton12 w93_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w93_12 : List Int := [-1,6,1,-6,1,6,1,1,-6,-1,-6,-1]
private theorem k93_12 : ClosedSkeleton12 w93_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w93_13 : List Int := [-1,6,1,6,1,6,1,1,-6,-1,-6,-1]
private theorem k93_13 : ClosedSkeleton12 w93_13 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w93_13 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w93_13 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w93_13 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w93_13 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w93_13 28 (by decide +kernel))
def bucket93 : List (List Int) := [w93_0,w93_1,w93_2,w93_3,w93_4,w93_5,w93_6,w93_7,w93_8,w93_9,w93_10,w93_11,w93_12,w93_13]
private theorem cov93 : dfaShardWords suffix93 6 = bucket93 := by decide +kernel
theorem close93 (v : List Int) (hv : v ∈ dfaShardWords suffix93 6) : ClosedSkeleton12 v := by
  rw [cov93] at hv
  simp only [bucket93,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k93_0
  · exact hv.symm ▸ k93_1
  · exact hv.symm ▸ k93_2
  · exact hv.symm ▸ k93_3
  · exact hv.symm ▸ k93_4
  · exact hv.symm ▸ k93_5
  · exact hv.symm ▸ k93_6
  · exact hv.symm ▸ k93_7
  · exact hv.symm ▸ k93_8
  · exact hv.symm ▸ k93_9
  · exact hv.symm ▸ k93_10
  · exact hv.symm ▸ k93_11
  · exact hv.symm ▸ k93_12
  · exact hv.symm ▸ k93_13
#print axioms close93
end AK3.Cost13.Batch
