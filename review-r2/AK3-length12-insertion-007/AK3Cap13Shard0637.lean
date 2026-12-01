import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix637 : List Int := [1,6,1,6,1,-6]
private def w637_0 : List Int := [-6,-6,1,6,1,1,1,6,1,6,1,-6]
private theorem k637_0 : ClosedSkeleton12 w637_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w637_1 : List Int := [-1,6,-1,-6,-6,1,1,6,1,6,1,-6]
private theorem k637_1 : ClosedSkeleton12 w637_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w637_2 : List Int := [1,1,6,-1,6,1,1,6,1,6,1,-6]
private theorem k637_2 : ClosedSkeleton12 w637_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w637_3 : List Int := [1,6,6,-1,-1,-6,1,6,1,6,1,-6]
private theorem k637_3 : ClosedSkeleton12 w637_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w637_4 : List Int := [-1,-1,6,6,-1,-6,1,6,1,6,1,-6]
private theorem k637_4 : ClosedSkeleton12 w637_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w637_5 : List Int := [1,6,6,1,1,-6,1,6,1,6,1,-6]
private theorem k637_5 : ClosedSkeleton12 w637_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w637_6 : List Int := [-1,-1,6,6,1,-6,1,6,1,6,1,-6]
private theorem k637_6 : ClosedSkeleton12 w637_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w637_7 : List Int := [-6,-1,6,-1,-6,-6,1,6,1,6,1,-6]
private theorem k637_7 : ClosedSkeleton12 w637_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w637_8 : List Int := [1,-6,-6,-6,-6,-6,1,6,1,6,1,-6]
private theorem k637_8 : ClosedSkeleton12 w637_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w637_9 : List Int := [-1,-1,-1,-1,-1,6,1,6,1,6,1,-6]
private theorem k637_9 : ClosedSkeleton12 w637_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w637_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w637_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w637_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w637_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w637_9 28 (by decide +kernel))
private def w637_10 : List Int := [-6,1,1,6,-1,6,1,6,1,6,1,-6]
private theorem k637_10 : ClosedSkeleton12 w637_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w637_11 : List Int := [1,-6,-1,-1,6,6,1,6,1,6,1,-6]
private theorem k637_11 : ClosedSkeleton12 w637_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w637_12 : List Int := [1,-6,1,1,6,6,1,6,1,6,1,-6]
private theorem k637_12 : ClosedSkeleton12 w637_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w637_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w637_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w637_12 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w637_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w637_12 28 (by decide +kernel))
def bucket637 : List (List Int) := [w637_0,w637_1,w637_2,w637_3,w637_4,w637_5,w637_6,w637_7,w637_8,w637_9,w637_10,w637_11,w637_12]
private theorem cov637 : dfaShardWords suffix637 6 = bucket637 := by decide +kernel
theorem close637 (v : List Int) (hv : v ∈ dfaShardWords suffix637 6) : ClosedSkeleton12 v := by
  rw [cov637] at hv
  simp only [bucket637,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k637_0
  · exact hv.symm ▸ k637_1
  · exact hv.symm ▸ k637_2
  · exact hv.symm ▸ k637_3
  · exact hv.symm ▸ k637_4
  · exact hv.symm ▸ k637_5
  · exact hv.symm ▸ k637_6
  · exact hv.symm ▸ k637_7
  · exact hv.symm ▸ k637_8
  · exact hv.symm ▸ k637_9
  · exact hv.symm ▸ k637_10
  · exact hv.symm ▸ k637_11
  · exact hv.symm ▸ k637_12
#print axioms close637
end AK3.Cost13.Batch
