import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix182 : List Int := [6,-1,6,-1,6,-1]
private def w182_0 : List Int := [6,1,6,-1,-1,-1,6,-1,6,-1,6,-1]
private theorem k182_0 : ClosedSkeleton12 w182_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w182_1 : List Int := [-1,6,-1,-6,-6,-1,6,-1,6,-1,6,-1]
private theorem k182_1 : ClosedSkeleton12 w182_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w182_2 : List Int := [1,1,6,-1,6,-1,6,-1,6,-1,6,-1]
private theorem k182_2 : ClosedSkeleton12 w182_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w182_3 : List Int := [1,6,1,1,1,1,6,-1,6,-1,6,-1]
private theorem k182_3 : ClosedSkeleton12 w182_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w182_4 : List Int := [6,1,6,1,1,1,6,-1,6,-1,6,-1]
private theorem k182_4 : ClosedSkeleton12 w182_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w182_5 : List Int := [-1,-1,-6,-1,-6,1,6,-1,6,-1,6,-1]
private theorem k182_5 : ClosedSkeleton12 w182_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w182_6 : List Int := [-1,-1,-6,1,-6,1,6,-1,6,-1,6,-1]
private theorem k182_6 : ClosedSkeleton12 w182_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w182_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w182_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w182_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w182_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w182_6 28 (by decide +kernel))
private def w182_7 : List Int := [-6,-6,-6,1,6,1,6,-1,6,-1,6,-1]
private theorem k182_7 : ClosedSkeleton12 w182_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w182_8 : List Int := [6,6,6,1,6,1,6,-1,6,-1,6,-1]
private theorem k182_8 : ClosedSkeleton12 w182_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w182_9 : List Int := [1,-6,-1,6,6,1,6,-1,6,-1,6,-1]
private theorem k182_9 : ClosedSkeleton12 w182_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w182_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w182_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w182_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w182_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w182_9 28 (by decide +kernel))
private def w182_10 : List Int := [1,-6,1,6,6,1,6,-1,6,-1,6,-1]
private theorem k182_10 : ClosedSkeleton12 w182_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w182_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w182_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w182_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w182_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w182_10 28 (by decide +kernel))
private def w182_11 : List Int := [6,1,1,-6,-1,6,6,-1,6,-1,6,-1]
private theorem k182_11 : ClosedSkeleton12 w182_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w182_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w182_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w182_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w182_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w182_11 28 (by decide +kernel))
private def w182_12 : List Int := [6,1,1,6,-1,6,6,-1,6,-1,6,-1]
private theorem k182_12 : ClosedSkeleton12 w182_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w182_13 : List Int := [6,6,6,6,1,6,6,-1,6,-1,6,-1]
private theorem k182_13 : ClosedSkeleton12 w182_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w182_14 : List Int := [-6,1,-6,1,6,6,6,-1,6,-1,6,-1]
private theorem k182_14 : ClosedSkeleton12 w182_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket182 : List (List Int) := [w182_0,w182_1,w182_2,w182_3,w182_4,w182_5,w182_6,w182_7,w182_8,w182_9,w182_10,w182_11,w182_12,w182_13,w182_14]
private theorem cov182 : dfaShardWords suffix182 6 = bucket182 := by decide +kernel
theorem close182 (v : List Int) (hv : v ∈ dfaShardWords suffix182 6) : ClosedSkeleton12 v := by
  rw [cov182] at hv
  simp only [bucket182,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k182_0
  · exact hv.symm ▸ k182_1
  · exact hv.symm ▸ k182_2
  · exact hv.symm ▸ k182_3
  · exact hv.symm ▸ k182_4
  · exact hv.symm ▸ k182_5
  · exact hv.symm ▸ k182_6
  · exact hv.symm ▸ k182_7
  · exact hv.symm ▸ k182_8
  · exact hv.symm ▸ k182_9
  · exact hv.symm ▸ k182_10
  · exact hv.symm ▸ k182_11
  · exact hv.symm ▸ k182_12
  · exact hv.symm ▸ k182_13
  · exact hv.symm ▸ k182_14
#print axioms close182
end AK3.Cost13.Batch
