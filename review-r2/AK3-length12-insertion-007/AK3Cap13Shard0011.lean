import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix11 : List Int := [6,-1,-6,-1,-1,-1]
private def w11_0 : List Int := [-6,1,1,-6,-1,-1,6,-1,-6,-1,-1,-1]
private theorem k11_0 : ClosedSkeleton12 w11_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w11_1 : List Int := [1,1,-6,-6,-1,-1,6,-1,-6,-1,-1,-1]
private theorem k11_1 : ClosedSkeleton12 w11_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w11_2 : List Int := [1,6,1,1,-6,-1,6,-1,-6,-1,-1,-1]
private theorem k11_2 : ClosedSkeleton12 w11_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w11_3 : List Int := [6,1,6,1,-6,-1,6,-1,-6,-1,-1,-1]
private theorem k11_3 : ClosedSkeleton12 w11_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w11_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w11_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w11_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w11_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w11_3 28 (by decide +kernel))
private def w11_4 : List Int := [-6,1,-6,-1,6,-1,6,-1,-6,-1,-1,-1]
private theorem k11_4 : ClosedSkeleton12 w11_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w11_5 : List Int := [6,1,-6,1,6,-1,6,-1,-6,-1,-1,-1]
private theorem k11_5 : ClosedSkeleton12 w11_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w11_6 : List Int := [6,6,-1,6,6,1,6,-1,-6,-1,-1,-1]
private theorem k11_6 : ClosedSkeleton12 w11_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w11_7 : List Int := [-1,6,6,6,6,1,6,-1,-6,-1,-1,-1]
private theorem k11_7 : ClosedSkeleton12 w11_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w11_8 : List Int := [1,1,6,-1,-1,6,6,-1,-6,-1,-1,-1]
private theorem k11_8 : ClosedSkeleton12 w11_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w11_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w11_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w11_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w11_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w11_8 28 (by decide +kernel))
private def w11_9 : List Int := [1,6,-1,-6,-1,6,6,-1,-6,-1,-1,-1]
private theorem k11_9 : ClosedSkeleton12 w11_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w11_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w11_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w11_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w11_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w11_9 28 (by decide +kernel))
private def w11_10 : List Int := [-6,-1,6,6,1,6,6,-1,-6,-1,-1,-1]
private theorem k11_10 : ClosedSkeleton12 w11_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w11_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w11_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w11_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w11_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w11_10 28 (by decide +kernel))
private def w11_11 : List Int := [-1,-6,-6,1,6,6,6,-1,-6,-1,-1,-1]
private theorem k11_11 : ClosedSkeleton12 w11_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w11_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w11_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w11_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w11_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w11_11 28 (by decide +kernel))
def bucket11 : List (List Int) := [w11_0,w11_1,w11_2,w11_3,w11_4,w11_5,w11_6,w11_7,w11_8,w11_9,w11_10,w11_11]
private theorem cov11 : dfaShardWords suffix11 6 = bucket11 := by decide +kernel
theorem close11 (v : List Int) (hv : v ∈ dfaShardWords suffix11 6) : ClosedSkeleton12 v := by
  rw [cov11] at hv
  simp only [bucket11,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k11_0
  · exact hv.symm ▸ k11_1
  · exact hv.symm ▸ k11_2
  · exact hv.symm ▸ k11_3
  · exact hv.symm ▸ k11_4
  · exact hv.symm ▸ k11_5
  · exact hv.symm ▸ k11_6
  · exact hv.symm ▸ k11_7
  · exact hv.symm ▸ k11_8
  · exact hv.symm ▸ k11_9
  · exact hv.symm ▸ k11_10
  · exact hv.symm ▸ k11_11
#print axioms close11
end AK3.Cost13.Batch
