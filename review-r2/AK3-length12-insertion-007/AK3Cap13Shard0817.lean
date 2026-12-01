import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix817 : List Int := [1,6,1,1,1,6]
private def w817_0 : List Int := [-6,-1,6,6,1,1,1,6,1,1,1,6]
private theorem k817_0 : ClosedSkeleton12 w817_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w817_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w817_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w817_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w817_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w817_0 28 (by decide +kernel))
private def w817_1 : List Int := [-1,-6,-6,1,-6,1,1,6,1,1,1,6]
private theorem k817_1 : ClosedSkeleton12 w817_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w817_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w817_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w817_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w817_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w817_1 28 (by decide +kernel))
private def w817_2 : List Int := [-1,-6,-6,1,6,1,1,6,1,1,1,6]
private theorem k817_2 : ClosedSkeleton12 w817_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w817_3 : List Int := [6,1,6,-1,-1,-6,1,6,1,1,1,6]
private theorem k817_3 : ClosedSkeleton12 w817_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w817_4 : List Int := [-6,-6,1,6,1,-6,1,6,1,1,1,6]
private theorem k817_4 : ClosedSkeleton12 w817_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w817_5 : List Int := [-1,6,-1,-6,-6,-6,1,6,1,1,1,6]
private theorem k817_5 : ClosedSkeleton12 w817_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w817_6 : List Int := [6,1,-6,-1,-1,6,1,6,1,1,1,6]
private theorem k817_6 : ClosedSkeleton12 w817_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w817_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w817_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w817_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w817_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w817_6 28 (by decide +kernel))
private def w817_7 : List Int := [6,6,1,-6,-1,6,1,6,1,1,1,6]
private theorem k817_7 : ClosedSkeleton12 w817_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w817_8 : List Int := [-6,1,-6,1,1,6,1,6,1,1,1,6]
private theorem k817_8 : ClosedSkeleton12 w817_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w817_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w817_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w817_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w817_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w817_8 28 (by decide +kernel))
private def w817_9 : List Int := [-6,-6,1,-6,1,6,1,6,1,1,1,6]
private theorem k817_9 : ClosedSkeleton12 w817_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w817_10 : List Int := [-1,-1,6,-1,6,6,1,6,1,1,1,6]
private theorem k817_10 : ClosedSkeleton12 w817_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w817_11 : List Int := [-1,6,-1,6,6,6,1,6,1,1,1,6]
private theorem k817_11 : ClosedSkeleton12 w817_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket817 : List (List Int) := [w817_0,w817_1,w817_2,w817_3,w817_4,w817_5,w817_6,w817_7,w817_8,w817_9,w817_10,w817_11]
private theorem cov817 : dfaShardWords suffix817 6 = bucket817 := by decide +kernel
theorem close817 (v : List Int) (hv : v ∈ dfaShardWords suffix817 6) : ClosedSkeleton12 v := by
  rw [cov817] at hv
  simp only [bucket817,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k817_0
  · exact hv.symm ▸ k817_1
  · exact hv.symm ▸ k817_2
  · exact hv.symm ▸ k817_3
  · exact hv.symm ▸ k817_4
  · exact hv.symm ▸ k817_5
  · exact hv.symm ▸ k817_6
  · exact hv.symm ▸ k817_7
  · exact hv.symm ▸ k817_8
  · exact hv.symm ▸ k817_9
  · exact hv.symm ▸ k817_10
  · exact hv.symm ▸ k817_11
#print axioms close817
end AK3.Cost13.Batch
