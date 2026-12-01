import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix720 : List Int := [-1,-1,-6,-6,-6,-6]
private def w720_0 : List Int := [-1,6,-1,-1,-1,-1,-1,-1,-6,-6,-6,-6]
private theorem k720_0 : ClosedSkeleton12 w720_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w720_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w720_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w720_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w720_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w720_0 28 (by decide +kernel))
private def w720_1 : List Int := [-6,-6,-6,-1,6,-1,-1,-1,-6,-6,-6,-6]
private theorem k720_1 : ClosedSkeleton12 w720_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w720_2 : List Int := [6,6,6,-1,6,-1,-1,-1,-6,-6,-6,-6]
private theorem k720_2 : ClosedSkeleton12 w720_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w720_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w720_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w720_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w720_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w720_2 28 (by decide +kernel))
private def w720_3 : List Int := [-1,-1,-6,-6,-1,-6,-1,-1,-6,-6,-6,-6]
private theorem k720_3 : ClosedSkeleton12 w720_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w720_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w720_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w720_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w720_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w720_3 28 (by decide +kernel))
private def w720_4 : List Int := [1,-6,-6,1,1,-6,-1,-1,-6,-6,-6,-6]
private theorem k720_4 : ClosedSkeleton12 w720_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w720_5 : List Int := [6,-1,-1,6,1,-6,-1,-1,-6,-6,-6,-6]
private theorem k720_5 : ClosedSkeleton12 w720_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w720_6 : List Int := [-6,1,-6,-1,-6,-6,-1,-1,-6,-6,-6,-6]
private theorem k720_6 : ClosedSkeleton12 w720_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w720_7 : List Int := [6,1,-6,1,-6,-6,-1,-1,-6,-6,-6,-6]
private theorem k720_7 : ClosedSkeleton12 w720_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w720_8 : List Int := [-6,-1,-1,-6,-1,6,-1,-1,-6,-6,-6,-6]
private theorem k720_8 : ClosedSkeleton12 w720_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w720_9 : List Int := [6,-1,-1,-6,1,6,-1,-1,-6,-6,-6,-6]
private theorem k720_9 : ClosedSkeleton12 w720_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w720_10 : List Int := [1,6,1,1,6,6,-1,-1,-6,-6,-6,-6]
private theorem k720_10 : ClosedSkeleton12 w720_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w720_11 : List Int := [6,1,6,1,6,6,-1,-1,-6,-6,-6,-6]
private theorem k720_11 : ClosedSkeleton12 w720_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket720 : List (List Int) := [w720_0,w720_1,w720_2,w720_3,w720_4,w720_5,w720_6,w720_7,w720_8,w720_9,w720_10,w720_11]
private theorem cov720 : dfaShardWords suffix720 6 = bucket720 := by decide +kernel
theorem close720 (v : List Int) (hv : v ∈ dfaShardWords suffix720 6) : ClosedSkeleton12 v := by
  rw [cov720] at hv
  simp only [bucket720,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k720_0
  · exact hv.symm ▸ k720_1
  · exact hv.symm ▸ k720_2
  · exact hv.symm ▸ k720_3
  · exact hv.symm ▸ k720_4
  · exact hv.symm ▸ k720_5
  · exact hv.symm ▸ k720_6
  · exact hv.symm ▸ k720_7
  · exact hv.symm ▸ k720_8
  · exact hv.symm ▸ k720_9
  · exact hv.symm ▸ k720_10
  · exact hv.symm ▸ k720_11
#print axioms close720
end AK3.Cost13.Batch
