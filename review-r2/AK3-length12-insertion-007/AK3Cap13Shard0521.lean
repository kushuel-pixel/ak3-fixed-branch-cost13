import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix521 : List Int := [6,6,-1,-6,-1,-6]
private def w521_0 : List Int := [6,1,-6,-6,-1,-1,6,6,-1,-6,-1,-6]
private theorem k521_0 : ClosedSkeleton12 w521_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w521_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w521_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w521_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w521_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w521_0 28 (by decide +kernel))
private def w521_1 : List Int := [1,6,6,-1,-6,-1,6,6,-1,-6,-1,-6]
private theorem k521_1 : ClosedSkeleton12 w521_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w521_2 : List Int := [1,6,6,1,-6,-1,6,6,-1,-6,-1,-6]
private theorem k521_2 : ClosedSkeleton12 w521_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w521_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w521_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w521_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w521_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w521_2 28 (by decide +kernel))
private def w521_3 : List Int := [1,1,1,1,6,-1,6,6,-1,-6,-1,-6]
private theorem k521_3 : ClosedSkeleton12 w521_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w521_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w521_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w521_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w521_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w521_3 28 (by decide +kernel))
private def w521_4 : List Int := [1,-6,-1,-6,1,1,6,6,-1,-6,-1,-6]
private theorem k521_4 : ClosedSkeleton12 w521_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w521_5 : List Int := [1,-6,1,-6,1,1,6,6,-1,-6,-1,-6]
private theorem k521_5 : ClosedSkeleton12 w521_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w521_6 : List Int := [6,-1,-1,-6,-6,1,6,6,-1,-6,-1,-6]
private theorem k521_6 : ClosedSkeleton12 w521_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w521_7 : List Int := [-6,-6,-1,-1,6,1,6,6,-1,-6,-1,-6]
private theorem k521_7 : ClosedSkeleton12 w521_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w521_8 : List Int := [6,6,-1,-6,-1,6,6,6,-1,-6,-1,-6]
private theorem k521_8 : ClosedSkeleton12 w521_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w521_9 : List Int := [-6,-1,-6,1,1,6,6,6,-1,-6,-1,-6]
private theorem k521_9 : ClosedSkeleton12 w521_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w521_10 : List Int := [1,6,-1,6,6,6,6,6,-1,-6,-1,-6]
private theorem k521_10 : ClosedSkeleton12 w521_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket521 : List (List Int) := [w521_0,w521_1,w521_2,w521_3,w521_4,w521_5,w521_6,w521_7,w521_8,w521_9,w521_10]
private theorem cov521 : dfaShardWords suffix521 6 = bucket521 := by decide +kernel
theorem close521 (v : List Int) (hv : v ∈ dfaShardWords suffix521 6) : ClosedSkeleton12 v := by
  rw [cov521] at hv
  simp only [bucket521,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k521_0
  · exact hv.symm ▸ k521_1
  · exact hv.symm ▸ k521_2
  · exact hv.symm ▸ k521_3
  · exact hv.symm ▸ k521_4
  · exact hv.symm ▸ k521_5
  · exact hv.symm ▸ k521_6
  · exact hv.symm ▸ k521_7
  · exact hv.symm ▸ k521_8
  · exact hv.symm ▸ k521_9
  · exact hv.symm ▸ k521_10
#print axioms close521
end AK3.Cost13.Batch
