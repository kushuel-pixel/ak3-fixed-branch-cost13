import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix938 : List Int := [6,-1,6,1,6,6]
private def w938_0 : List Int := [-6,-1,-1,6,-1,-1,6,-1,6,1,6,6]
private theorem k938_0 : ClosedSkeleton12 w938_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w938_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w938_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w938_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w938_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w938_0 28 (by decide +kernel))
private def w938_1 : List Int := [6,1,-6,-1,-6,-1,6,-1,6,1,6,6]
private theorem k938_1 : ClosedSkeleton12 w938_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w938_2 : List Int := [6,6,1,-6,-6,-1,6,-1,6,1,6,6]
private theorem k938_2 : ClosedSkeleton12 w938_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w938_3 : List Int := [-1,-6,1,1,6,-1,6,-1,6,1,6,6]
private theorem k938_3 : ClosedSkeleton12 w938_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w938_4 : List Int := [-6,-1,-1,6,1,1,6,-1,6,1,6,6]
private theorem k938_4 : ClosedSkeleton12 w938_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w938_5 : List Int := [6,1,-6,-1,-6,1,6,-1,6,1,6,6]
private theorem k938_5 : ClosedSkeleton12 w938_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w938_6 : List Int := [6,6,1,-6,-6,1,6,-1,6,1,6,6]
private theorem k938_6 : ClosedSkeleton12 w938_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w938_7 : List Int := [-1,-6,1,1,6,1,6,-1,6,1,6,6]
private theorem k938_7 : ClosedSkeleton12 w938_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w938_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w938_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w938_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w938_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w938_7 28 (by decide +kernel))
private def w938_8 : List Int := [-6,1,1,1,1,6,6,-1,6,1,6,6]
private theorem k938_8 : ClosedSkeleton12 w938_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w938_9 : List Int := [1,1,-6,1,1,6,6,-1,6,1,6,6]
private theorem k938_9 : ClosedSkeleton12 w938_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w938_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w938_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w938_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w938_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w938_9 28 (by decide +kernel))
def bucket938 : List (List Int) := [w938_0,w938_1,w938_2,w938_3,w938_4,w938_5,w938_6,w938_7,w938_8,w938_9]
private theorem cov938 : dfaShardWords suffix938 6 = bucket938 := by decide +kernel
theorem close938 (v : List Int) (hv : v ∈ dfaShardWords suffix938 6) : ClosedSkeleton12 v := by
  rw [cov938] at hv
  simp only [bucket938,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k938_0
  · exact hv.symm ▸ k938_1
  · exact hv.symm ▸ k938_2
  · exact hv.symm ▸ k938_3
  · exact hv.symm ▸ k938_4
  · exact hv.symm ▸ k938_5
  · exact hv.symm ▸ k938_6
  · exact hv.symm ▸ k938_7
  · exact hv.symm ▸ k938_8
  · exact hv.symm ▸ k938_9
#print axioms close938
end AK3.Cost13.Batch
