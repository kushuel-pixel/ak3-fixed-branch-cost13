import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix804 : List Int := [1,1,6,6,-1,6]
private def w804_0 : List Int := [-6,1,1,6,1,1,1,1,6,6,-1,6]
private theorem k804_0 : ClosedSkeleton12 w804_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w804_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w804_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w804_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w804_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w804_0 28 (by decide +kernel))
private def w804_1 : List Int := [6,-1,-6,1,-6,1,1,1,6,6,-1,6]
private theorem k804_1 : ClosedSkeleton12 w804_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w804_2 : List Int := [6,-1,6,1,-6,1,1,1,6,6,-1,6]
private theorem k804_2 : ClosedSkeleton12 w804_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w804_3 : List Int := [-1,-6,-1,-1,6,1,1,1,6,6,-1,6]
private theorem k804_3 : ClosedSkeleton12 w804_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w804_4 : List Int := [6,1,-6,-6,-1,-6,1,1,6,6,-1,6]
private theorem k804_4 : ClosedSkeleton12 w804_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w804_5 : List Int := [-1,6,-1,6,1,-6,1,1,6,6,-1,6]
private theorem k804_5 : ClosedSkeleton12 w804_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w804_6 : List Int := [1,6,6,-1,-6,-6,1,1,6,6,-1,6]
private theorem k804_6 : ClosedSkeleton12 w804_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w804_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w804_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w804_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w804_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w804_6 28 (by decide +kernel))
private def w804_7 : List Int := [1,6,6,1,-6,-6,1,1,6,6,-1,6]
private theorem k804_7 : ClosedSkeleton12 w804_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w804_8 : List Int := [-1,-1,-6,-1,-1,6,1,1,6,6,-1,6]
private theorem k804_8 : ClosedSkeleton12 w804_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w804_9 : List Int := [-1,-1,-6,1,1,6,1,1,6,6,-1,6]
private theorem k804_9 : ClosedSkeleton12 w804_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket804 : List (List Int) := [w804_0,w804_1,w804_2,w804_3,w804_4,w804_5,w804_6,w804_7,w804_8,w804_9]
private theorem cov804 : dfaShardWords suffix804 6 = bucket804 := by decide +kernel
theorem close804 (v : List Int) (hv : v ∈ dfaShardWords suffix804 6) : ClosedSkeleton12 v := by
  rw [cov804] at hv
  simp only [bucket804,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k804_0
  · exact hv.symm ▸ k804_1
  · exact hv.symm ▸ k804_2
  · exact hv.symm ▸ k804_3
  · exact hv.symm ▸ k804_4
  · exact hv.symm ▸ k804_5
  · exact hv.symm ▸ k804_6
  · exact hv.symm ▸ k804_7
  · exact hv.symm ▸ k804_8
  · exact hv.symm ▸ k804_9
#print axioms close804
end AK3.Cost13.Batch
