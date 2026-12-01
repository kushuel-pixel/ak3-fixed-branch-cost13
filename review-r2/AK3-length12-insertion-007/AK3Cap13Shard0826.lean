import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix826 : List Int := [1,-6,-6,1,1,6]
private def w826_0 : List Int := [6,6,6,6,1,1,1,-6,-6,1,1,6]
private theorem k826_0 : ClosedSkeleton12 w826_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w826_1 : List Int := [1,6,-1,-1,-6,1,1,-6,-6,1,1,6]
private theorem k826_1 : ClosedSkeleton12 w826_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w826_2 : List Int := [-6,1,-6,1,6,1,1,-6,-6,1,1,6]
private theorem k826_2 : ClosedSkeleton12 w826_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w826_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w826_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w826_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w826_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w826_2 28 (by decide +kernel))
private def w826_3 : List Int := [6,-1,-1,-1,-1,-6,1,-6,-6,1,1,6]
private theorem k826_3 : ClosedSkeleton12 w826_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w826_4 : List Int := [-1,-6,1,-6,-1,-6,1,-6,-6,1,1,6]
private theorem k826_4 : ClosedSkeleton12 w826_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w826_5 : List Int := [1,6,1,-6,1,-6,1,-6,-6,1,1,6]
private theorem k826_5 : ClosedSkeleton12 w826_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w826_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w826_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w826_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w826_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w826_5 28 (by decide +kernel))
private def w826_6 : List Int := [-6,-6,1,1,-6,-6,1,-6,-6,1,1,6]
private theorem k826_6 : ClosedSkeleton12 w826_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w826_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w826_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w826_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w826_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w826_6 28 (by decide +kernel))
private def w826_7 : List Int := [6,1,1,-6,-6,-6,1,-6,-6,1,1,6]
private theorem k826_7 : ClosedSkeleton12 w826_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w826_8 : List Int := [6,-1,-1,-1,-1,6,1,-6,-6,1,1,6]
private theorem k826_8 : ClosedSkeleton12 w826_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w826_9 : List Int := [-1,-6,1,-6,-1,6,1,-6,-6,1,1,6]
private theorem k826_9 : ClosedSkeleton12 w826_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w826_10 : List Int := [1,6,1,-6,1,6,1,-6,-6,1,1,6]
private theorem k826_10 : ClosedSkeleton12 w826_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w826_11 : List Int := [-6,-6,1,1,6,6,1,-6,-6,1,1,6]
private theorem k826_11 : ClosedSkeleton12 w826_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w826_12 : List Int := [6,1,1,6,6,6,1,-6,-6,1,1,6]
private theorem k826_12 : ClosedSkeleton12 w826_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket826 : List (List Int) := [w826_0,w826_1,w826_2,w826_3,w826_4,w826_5,w826_6,w826_7,w826_8,w826_9,w826_10,w826_11,w826_12]
private theorem cov826 : dfaShardWords suffix826 6 = bucket826 := by decide +kernel
theorem close826 (v : List Int) (hv : v ∈ dfaShardWords suffix826 6) : ClosedSkeleton12 v := by
  rw [cov826] at hv
  simp only [bucket826,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k826_0
  · exact hv.symm ▸ k826_1
  · exact hv.symm ▸ k826_2
  · exact hv.symm ▸ k826_3
  · exact hv.symm ▸ k826_4
  · exact hv.symm ▸ k826_5
  · exact hv.symm ▸ k826_6
  · exact hv.symm ▸ k826_7
  · exact hv.symm ▸ k826_8
  · exact hv.symm ▸ k826_9
  · exact hv.symm ▸ k826_10
  · exact hv.symm ▸ k826_11
  · exact hv.symm ▸ k826_12
#print axioms close826
end AK3.Cost13.Batch
