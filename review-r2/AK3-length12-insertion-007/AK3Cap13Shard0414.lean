import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix414 : List Int := [-1,-1,-6,-1,6,1]
private def w414_0 : List Int := [-1,-1,-1,-1,-1,-1,-1,-1,-6,-1,6,1]
private theorem k414_0 : ClosedSkeleton12 w414_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w414_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w414_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w414_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w414_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w414_0 28 (by decide +kernel))
private def w414_1 : List Int := [-6,1,1,6,-1,-1,-1,-1,-6,-1,6,1]
private theorem k414_1 : ClosedSkeleton12 w414_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w414_2 : List Int := [6,1,6,-1,-6,-1,-1,-1,-6,-1,6,1]
private theorem k414_2 : ClosedSkeleton12 w414_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w414_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w414_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w414_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w414_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w414_2 28 (by decide +kernel))
private def w414_3 : List Int := [1,-6,-1,-1,6,-1,-1,-1,-6,-1,6,1]
private theorem k414_3 : ClosedSkeleton12 w414_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w414_4 : List Int := [1,-6,1,1,6,-1,-1,-1,-6,-1,6,1]
private theorem k414_4 : ClosedSkeleton12 w414_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w414_5 : List Int := [1,6,1,-6,-1,-6,-1,-1,-6,-1,6,1]
private theorem k414_5 : ClosedSkeleton12 w414_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w414_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w414_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w414_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w414_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w414_5 28 (by decide +kernel))
private def w414_6 : List Int := [6,-1,-6,-6,1,-6,-1,-1,-6,-1,6,1]
private theorem k414_6 : ClosedSkeleton12 w414_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w414_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w414_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w414_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w414_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w414_6 28 (by decide +kernel))
private def w414_7 : List Int := [6,-1,6,6,1,-6,-1,-1,-6,-1,6,1]
private theorem k414_7 : ClosedSkeleton12 w414_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w414_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w414_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w414_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w414_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w414_7 28 (by decide +kernel))
private def w414_8 : List Int := [-1,6,6,1,-6,-6,-1,-1,-6,-1,6,1]
private theorem k414_8 : ClosedSkeleton12 w414_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w414_9 : List Int := [-6,-6,-6,-6,-6,-6,-1,-1,-6,-1,6,1]
private theorem k414_9 : ClosedSkeleton12 w414_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w414_10 : List Int := [1,1,-6,-1,-1,6,-1,-1,-6,-1,6,1]
private theorem k414_10 : ClosedSkeleton12 w414_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w414_11 : List Int := [6,6,6,6,6,6,-1,-1,-6,-1,6,1]
private theorem k414_11 : ClosedSkeleton12 w414_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket414 : List (List Int) := [w414_0,w414_1,w414_2,w414_3,w414_4,w414_5,w414_6,w414_7,w414_8,w414_9,w414_10,w414_11]
private theorem cov414 : dfaShardWords suffix414 6 = bucket414 := by decide +kernel
theorem close414 (v : List Int) (hv : v ∈ dfaShardWords suffix414 6) : ClosedSkeleton12 v := by
  rw [cov414] at hv
  simp only [bucket414,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k414_0
  · exact hv.symm ▸ k414_1
  · exact hv.symm ▸ k414_2
  · exact hv.symm ▸ k414_3
  · exact hv.symm ▸ k414_4
  · exact hv.symm ▸ k414_5
  · exact hv.symm ▸ k414_6
  · exact hv.symm ▸ k414_7
  · exact hv.symm ▸ k414_8
  · exact hv.symm ▸ k414_9
  · exact hv.symm ▸ k414_10
  · exact hv.symm ▸ k414_11
#print axioms close414
end AK3.Cost13.Batch
