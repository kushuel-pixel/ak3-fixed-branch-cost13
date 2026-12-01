import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix153 : List Int := [-1,-1,-6,-6,-6,-1]
private def w153_0 : List Int := [1,-6,-1,6,-1,-1,-1,-1,-6,-6,-6,-1]
private theorem k153_0 : ClosedSkeleton12 w153_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w153_1 : List Int := [1,-6,1,6,-1,-1,-1,-1,-6,-6,-6,-1]
private theorem k153_1 : ClosedSkeleton12 w153_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w153_2 : List Int := [-1,6,6,1,6,-1,-1,-1,-6,-6,-6,-1]
private theorem k153_2 : ClosedSkeleton12 w153_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w153_3 : List Int := [-1,6,-1,-1,-1,-6,-1,-1,-6,-6,-6,-1]
private theorem k153_3 : ClosedSkeleton12 w153_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w153_4 : List Int := [-1,6,1,1,1,-6,-1,-1,-6,-6,-6,-1]
private theorem k153_4 : ClosedSkeleton12 w153_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w153_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w153_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w153_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w153_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w153_4 28 (by decide +kernel))
private def w153_5 : List Int := [-1,-6,-1,-1,-1,6,-1,-1,-6,-6,-6,-1]
private theorem k153_5 : ClosedSkeleton12 w153_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w153_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w153_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w153_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w153_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w153_5 28 (by decide +kernel))
private def w153_6 : List Int := [-1,-1,-1,-6,-1,6,-1,-1,-6,-6,-6,-1]
private theorem k153_6 : ClosedSkeleton12 w153_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w153_7 : List Int := [1,1,1,-6,-1,6,-1,-1,-6,-6,-6,-1]
private theorem k153_7 : ClosedSkeleton12 w153_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w153_8 : List Int := [-1,-6,1,1,1,6,-1,-1,-6,-6,-6,-1]
private theorem k153_8 : ClosedSkeleton12 w153_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w153_9 : List Int := [-6,-1,6,6,6,6,-1,-1,-6,-6,-6,-1]
private theorem k153_9 : ClosedSkeleton12 w153_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket153 : List (List Int) := [w153_0,w153_1,w153_2,w153_3,w153_4,w153_5,w153_6,w153_7,w153_8,w153_9]
private theorem cov153 : dfaShardWords suffix153 6 = bucket153 := by decide +kernel
theorem close153 (v : List Int) (hv : v ∈ dfaShardWords suffix153 6) : ClosedSkeleton12 v := by
  rw [cov153] at hv
  simp only [bucket153,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k153_0
  · exact hv.symm ▸ k153_1
  · exact hv.symm ▸ k153_2
  · exact hv.symm ▸ k153_3
  · exact hv.symm ▸ k153_4
  · exact hv.symm ▸ k153_5
  · exact hv.symm ▸ k153_6
  · exact hv.symm ▸ k153_7
  · exact hv.symm ▸ k153_8
  · exact hv.symm ▸ k153_9
#print axioms close153
end AK3.Cost13.Batch
