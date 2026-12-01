import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix611 : List Int := [6,6,1,-6,1,-6]
private def w611_0 : List Int := [-1,-6,-1,-6,-1,-1,6,6,1,-6,1,-6]
private theorem k611_0 : ClosedSkeleton12 w611_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w611_1 : List Int := [-6,1,6,6,-1,-1,6,6,1,-6,1,-6]
private theorem k611_1 : ClosedSkeleton12 w611_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w611_2 : List Int := [-1,-6,-6,-1,-6,-1,6,6,1,-6,1,-6]
private theorem k611_2 : ClosedSkeleton12 w611_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w611_3 : List Int := [1,-6,-6,-1,6,-1,6,6,1,-6,1,-6]
private theorem k611_3 : ClosedSkeleton12 w611_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w611_4 : List Int := [-1,6,-1,-6,1,1,6,6,1,-6,1,-6]
private theorem k611_4 : ClosedSkeleton12 w611_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w611_5 : List Int := [1,6,-1,6,1,1,6,6,1,-6,1,-6]
private theorem k611_5 : ClosedSkeleton12 w611_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w611_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w611_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w611_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w611_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w611_5 28 (by decide +kernel))
private def w611_6 : List Int := [6,6,-1,-1,-6,1,6,6,1,-6,1,-6]
private theorem k611_6 : ClosedSkeleton12 w611_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w611_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w611_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w611_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w611_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w611_6 28 (by decide +kernel))
private def w611_7 : List Int := [-1,6,6,-1,-6,1,6,6,1,-6,1,-6]
private theorem k611_7 : ClosedSkeleton12 w611_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w611_8 : List Int := [-6,-1,-1,6,6,1,6,6,1,-6,1,-6]
private theorem k611_8 : ClosedSkeleton12 w611_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket611 : List (List Int) := [w611_0,w611_1,w611_2,w611_3,w611_4,w611_5,w611_6,w611_7,w611_8]
private theorem cov611 : dfaShardWords suffix611 6 = bucket611 := by decide +kernel
theorem close611 (v : List Int) (hv : v ∈ dfaShardWords suffix611 6) : ClosedSkeleton12 v := by
  rw [cov611] at hv
  simp only [bucket611,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k611_0
  · exact hv.symm ▸ k611_1
  · exact hv.symm ▸ k611_2
  · exact hv.symm ▸ k611_3
  · exact hv.symm ▸ k611_4
  · exact hv.symm ▸ k611_5
  · exact hv.symm ▸ k611_6
  · exact hv.symm ▸ k611_7
  · exact hv.symm ▸ k611_8
#print axioms close611
end AK3.Cost13.Batch
