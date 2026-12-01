import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix419 : List Int := [6,1,-6,-1,6,1]
private def w419_0 : List Int := [-6,1,-6,-6,-6,-1,6,1,-6,-1,6,1]
private theorem k419_0 : ClosedSkeleton12 w419_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w419_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w419_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w419_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w419_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w419_0 28 (by decide +kernel))
private def w419_1 : List Int := [-6,1,6,6,6,-1,6,1,-6,-1,6,1]
private theorem k419_1 : ClosedSkeleton12 w419_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w419_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w419_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w419_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w419_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w419_1 28 (by decide +kernel))
private def w419_2 : List Int := [-1,-6,1,1,1,1,6,1,-6,-1,6,1]
private theorem k419_2 : ClosedSkeleton12 w419_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w419_3 : List Int := [-6,-6,-6,-1,-6,1,6,1,-6,-1,6,1]
private theorem k419_3 : ClosedSkeleton12 w419_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w419_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w419_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w419_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w419_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w419_3 28 (by decide +kernel))
private def w419_4 : List Int := [6,6,6,-1,-6,1,6,1,-6,-1,6,1]
private theorem k419_4 : ClosedSkeleton12 w419_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w419_5 : List Int := [-6,-1,-6,-6,-6,1,6,1,-6,-1,6,1]
private theorem k419_5 : ClosedSkeleton12 w419_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w419_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w419_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w419_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w419_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w419_5 28 (by decide +kernel))
private def w419_6 : List Int := [-6,-1,6,6,6,1,6,1,-6,-1,6,1]
private theorem k419_6 : ClosedSkeleton12 w419_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w419_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w419_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w419_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w419_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w419_6 28 (by decide +kernel))
private def w419_7 : List Int := [-6,-6,-1,-1,-1,6,6,1,-6,-1,6,1]
private theorem k419_7 : ClosedSkeleton12 w419_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w419_8 : List Int := [-6,-6,1,1,1,6,6,1,-6,-1,6,1]
private theorem k419_8 : ClosedSkeleton12 w419_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w419_9 : List Int := [6,1,1,-6,1,6,6,1,-6,-1,6,1]
private theorem k419_9 : ClosedSkeleton12 w419_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w419_10 : List Int := [6,1,1,6,1,6,6,1,-6,-1,6,1]
private theorem k419_10 : ClosedSkeleton12 w419_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w419_11 : List Int := [-6,-1,6,1,6,6,6,1,-6,-1,6,1]
private theorem k419_11 : ClosedSkeleton12 w419_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket419 : List (List Int) := [w419_0,w419_1,w419_2,w419_3,w419_4,w419_5,w419_6,w419_7,w419_8,w419_9,w419_10,w419_11]
private theorem cov419 : dfaShardWords suffix419 6 = bucket419 := by decide +kernel
theorem close419 (v : List Int) (hv : v ∈ dfaShardWords suffix419 6) : ClosedSkeleton12 v := by
  rw [cov419] at hv
  simp only [bucket419,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k419_0
  · exact hv.symm ▸ k419_1
  · exact hv.symm ▸ k419_2
  · exact hv.symm ▸ k419_3
  · exact hv.symm ▸ k419_4
  · exact hv.symm ▸ k419_5
  · exact hv.symm ▸ k419_6
  · exact hv.symm ▸ k419_7
  · exact hv.symm ▸ k419_8
  · exact hv.symm ▸ k419_9
  · exact hv.symm ▸ k419_10
  · exact hv.symm ▸ k419_11
#print axioms close419
end AK3.Cost13.Batch
