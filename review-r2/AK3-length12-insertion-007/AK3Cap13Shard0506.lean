import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix506 : List Int := [6,-1,6,-1,-1,-6]
private def w506_0 : List Int := [-6,1,-6,-6,-1,-1,6,-1,6,-1,-1,-6]
private theorem k506_0 : ClosedSkeleton12 w506_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w506_1 : List Int := [-1,-6,-1,6,-1,-1,6,-1,6,-1,-1,-6]
private theorem k506_1 : ClosedSkeleton12 w506_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w506_2 : List Int := [-6,-1,-1,-6,-6,-1,6,-1,6,-1,-1,-6]
private theorem k506_2 : ClosedSkeleton12 w506_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w506_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w506_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w506_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w506_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w506_2 28 (by decide +kernel))
private def w506_3 : List Int := [6,6,-1,-1,6,-1,6,-1,6,-1,-1,-6]
private theorem k506_3 : ClosedSkeleton12 w506_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w506_4 : List Int := [-1,6,6,-1,6,-1,6,-1,6,-1,-1,-6]
private theorem k506_4 : ClosedSkeleton12 w506_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w506_5 : List Int := [-6,1,-6,-6,1,1,6,-1,6,-1,-1,-6]
private theorem k506_5 : ClosedSkeleton12 w506_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w506_6 : List Int := [-1,-6,-1,6,1,1,6,-1,6,-1,-1,-6]
private theorem k506_6 : ClosedSkeleton12 w506_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w506_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w506_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w506_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w506_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w506_6 28 (by decide +kernel))
private def w506_7 : List Int := [-6,-1,-1,-6,-6,1,6,-1,6,-1,-1,-6]
private theorem k506_7 : ClosedSkeleton12 w506_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w506_8 : List Int := [6,6,-1,-1,6,1,6,-1,6,-1,-1,-6]
private theorem k506_8 : ClosedSkeleton12 w506_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w506_9 : List Int := [-1,6,6,-1,6,1,6,-1,6,-1,-1,-6]
private theorem k506_9 : ClosedSkeleton12 w506_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w506_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w506_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w506_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w506_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w506_9 28 (by decide +kernel))
private def w506_10 : List Int := [-1,-1,-1,-6,1,6,6,-1,6,-1,-1,-6]
private theorem k506_10 : ClosedSkeleton12 w506_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w506_11 : List Int := [1,1,1,-6,1,6,6,-1,6,-1,-1,-6]
private theorem k506_11 : ClosedSkeleton12 w506_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w506_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w506_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w506_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w506_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w506_11 28 (by decide +kernel))
private def w506_12 : List Int := [-6,1,6,6,6,6,6,-1,6,-1,-1,-6]
private theorem k506_12 : ClosedSkeleton12 w506_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket506 : List (List Int) := [w506_0,w506_1,w506_2,w506_3,w506_4,w506_5,w506_6,w506_7,w506_8,w506_9,w506_10,w506_11,w506_12]
private theorem cov506 : dfaShardWords suffix506 6 = bucket506 := by decide +kernel
theorem close506 (v : List Int) (hv : v ∈ dfaShardWords suffix506 6) : ClosedSkeleton12 v := by
  rw [cov506] at hv
  simp only [bucket506,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k506_0
  · exact hv.symm ▸ k506_1
  · exact hv.symm ▸ k506_2
  · exact hv.symm ▸ k506_3
  · exact hv.symm ▸ k506_4
  · exact hv.symm ▸ k506_5
  · exact hv.symm ▸ k506_6
  · exact hv.symm ▸ k506_7
  · exact hv.symm ▸ k506_8
  · exact hv.symm ▸ k506_9
  · exact hv.symm ▸ k506_10
  · exact hv.symm ▸ k506_11
  · exact hv.symm ▸ k506_12
#print axioms close506
end AK3.Cost13.Batch
