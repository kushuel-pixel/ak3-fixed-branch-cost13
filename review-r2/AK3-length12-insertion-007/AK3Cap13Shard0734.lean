import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix734 : List Int := [-6,-6,-1,-1,-1,6]
private def w734_0 : List Int := [-1,-6,-6,-1,-1,-1,-6,-6,-1,-1,-1,6]
private theorem k734_0 : ClosedSkeleton12 w734_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w734_1 : List Int := [-1,6,-1,-1,-6,-1,-6,-6,-1,-1,-1,6]
private theorem k734_1 : ClosedSkeleton12 w734_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w734_2 : List Int := [-6,-1,-6,1,-6,-1,-6,-6,-1,-1,-1,6]
private theorem k734_2 : ClosedSkeleton12 w734_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w734_3 : List Int := [-1,6,-1,-1,6,-1,-6,-6,-1,-1,-1,6]
private theorem k734_3 : ClosedSkeleton12 w734_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w734_4 : List Int := [-6,-1,-6,1,6,-1,-6,-6,-1,-1,-1,6]
private theorem k734_4 : ClosedSkeleton12 w734_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w734_5 : List Int := [-1,-6,-6,1,1,1,-6,-6,-1,-1,-1,6]
private theorem k734_5 : ClosedSkeleton12 w734_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w734_6 : List Int := [1,6,1,1,-6,1,-6,-6,-1,-1,-1,6]
private theorem k734_6 : ClosedSkeleton12 w734_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w734_7 : List Int := [6,1,6,1,-6,1,-6,-6,-1,-1,-1,6]
private theorem k734_7 : ClosedSkeleton12 w734_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w734_8 : List Int := [-6,1,-6,-1,6,1,-6,-6,-1,-1,-1,6]
private theorem k734_8 : ClosedSkeleton12 w734_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w734_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w734_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w734_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w734_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w734_8 28 (by decide +kernel))
private def w734_9 : List Int := [6,1,-6,1,6,1,-6,-6,-1,-1,-1,6]
private theorem k734_9 : ClosedSkeleton12 w734_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w734_10 : List Int := [-6,-1,-1,-1,-1,-6,-6,-6,-1,-1,-1,6]
private theorem k734_10 : ClosedSkeleton12 w734_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w734_11 : List Int := [-1,-1,-1,-1,-6,-6,-6,-6,-1,-1,-1,6]
private theorem k734_11 : ClosedSkeleton12 w734_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w734_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w734_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w734_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w734_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w734_11 28 (by decide +kernel))
def bucket734 : List (List Int) := [w734_0,w734_1,w734_2,w734_3,w734_4,w734_5,w734_6,w734_7,w734_8,w734_9,w734_10,w734_11]
private theorem cov734 : dfaShardWords suffix734 6 = bucket734 := by decide +kernel
theorem close734 (v : List Int) (hv : v ∈ dfaShardWords suffix734 6) : ClosedSkeleton12 v := by
  rw [cov734] at hv
  simp only [bucket734,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k734_0
  · exact hv.symm ▸ k734_1
  · exact hv.symm ▸ k734_2
  · exact hv.symm ▸ k734_3
  · exact hv.symm ▸ k734_4
  · exact hv.symm ▸ k734_5
  · exact hv.symm ▸ k734_6
  · exact hv.symm ▸ k734_7
  · exact hv.symm ▸ k734_8
  · exact hv.symm ▸ k734_9
  · exact hv.symm ▸ k734_10
  · exact hv.symm ▸ k734_11
#print axioms close734
end AK3.Cost13.Batch
