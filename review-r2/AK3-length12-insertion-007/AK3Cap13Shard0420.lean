import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix420 : List Int := [-1,-6,-6,-1,6,1]
private def w420_0 : List Int := [1,-6,-1,-6,-1,-1,-1,-6,-6,-1,6,1]
private theorem k420_0 : ClosedSkeleton12 w420_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w420_1 : List Int := [1,-6,1,-6,-1,-1,-1,-6,-6,-1,6,1]
private theorem k420_1 : ClosedSkeleton12 w420_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w420_2 : List Int := [-1,-6,-6,-1,6,-1,-1,-6,-6,-1,6,1]
private theorem k420_2 : ClosedSkeleton12 w420_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w420_3 : List Int := [-6,1,-6,-1,-1,-6,-1,-6,-6,-1,6,1]
private theorem k420_3 : ClosedSkeleton12 w420_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w420_4 : List Int := [6,6,1,-6,1,-6,-1,-6,-6,-1,6,1]
private theorem k420_4 : ClosedSkeleton12 w420_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w420_5 : List Int := [1,6,1,-6,-6,-6,-1,-6,-6,-1,6,1]
private theorem k420_5 : ClosedSkeleton12 w420_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w420_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w420_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w420_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w420_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w420_5 28 (by decide +kernel))
private def w420_6 : List Int := [-6,-6,-1,-6,-1,6,-1,-6,-6,-1,6,1]
private theorem k420_6 : ClosedSkeleton12 w420_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w420_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w420_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w420_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w420_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w420_6 28 (by decide +kernel))
private def w420_7 : List Int := [-6,-6,-1,6,-1,6,-1,-6,-6,-1,6,1]
private theorem k420_7 : ClosedSkeleton12 w420_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w420_8 : List Int := [6,-1,-6,1,1,6,-1,-6,-6,-1,6,1]
private theorem k420_8 : ClosedSkeleton12 w420_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w420_9 : List Int := [6,-1,6,1,1,6,-1,-6,-6,-1,6,1]
private theorem k420_9 : ClosedSkeleton12 w420_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w420_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w420_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w420_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w420_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w420_9 28 (by decide +kernel))
private def w420_10 : List Int := [-1,-1,-1,6,1,6,-1,-6,-6,-1,6,1]
private theorem k420_10 : ClosedSkeleton12 w420_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w420_11 : List Int := [1,1,1,6,1,6,-1,-6,-6,-1,6,1]
private theorem k420_11 : ClosedSkeleton12 w420_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w420_12 : List Int := [1,6,1,6,6,6,-1,-6,-6,-1,6,1]
private theorem k420_12 : ClosedSkeleton12 w420_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w420_13 : List Int := [6,1,6,6,6,6,-1,-6,-6,-1,6,1]
private theorem k420_13 : ClosedSkeleton12 w420_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket420 : List (List Int) := [w420_0,w420_1,w420_2,w420_3,w420_4,w420_5,w420_6,w420_7,w420_8,w420_9,w420_10,w420_11,w420_12,w420_13]
private theorem cov420 : dfaShardWords suffix420 6 = bucket420 := by decide +kernel
theorem close420 (v : List Int) (hv : v ∈ dfaShardWords suffix420 6) : ClosedSkeleton12 v := by
  rw [cov420] at hv
  simp only [bucket420,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k420_0
  · exact hv.symm ▸ k420_1
  · exact hv.symm ▸ k420_2
  · exact hv.symm ▸ k420_3
  · exact hv.symm ▸ k420_4
  · exact hv.symm ▸ k420_5
  · exact hv.symm ▸ k420_6
  · exact hv.symm ▸ k420_7
  · exact hv.symm ▸ k420_8
  · exact hv.symm ▸ k420_9
  · exact hv.symm ▸ k420_10
  · exact hv.symm ▸ k420_11
  · exact hv.symm ▸ k420_12
  · exact hv.symm ▸ k420_13
#print axioms close420
end AK3.Cost13.Batch
