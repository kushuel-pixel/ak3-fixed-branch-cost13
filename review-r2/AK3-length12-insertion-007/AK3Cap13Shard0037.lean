import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix37 : List Int := [-6,1,1,-6,-1,-1]
private def w37_0 : List Int := [6,1,-6,-1,-1,-1,-6,1,1,-6,-1,-1]
private theorem k37_0 : ClosedSkeleton12 w37_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w37_1 : List Int := [6,6,1,-6,-1,-1,-6,1,1,-6,-1,-1]
private theorem k37_1 : ClosedSkeleton12 w37_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w37_2 : List Int := [1,1,6,-1,-6,-1,-6,1,1,-6,-1,-1]
private theorem k37_2 : ClosedSkeleton12 w37_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w37_3 : List Int := [1,6,-1,-6,-6,-1,-6,1,1,-6,-1,-1]
private theorem k37_3 : ClosedSkeleton12 w37_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w37_4 : List Int := [-1,-1,6,-1,6,-1,-6,1,1,-6,-1,-1]
private theorem k37_4 : ClosedSkeleton12 w37_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w37_5 : List Int := [-1,6,-1,6,6,-1,-6,1,1,-6,-1,-1]
private theorem k37_5 : ClosedSkeleton12 w37_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w37_6 : List Int := [6,1,-6,1,1,1,-6,1,1,-6,-1,-1]
private theorem k37_6 : ClosedSkeleton12 w37_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w37_7 : List Int := [1,1,-6,-1,-6,1,-6,1,1,-6,-1,-1]
private theorem k37_7 : ClosedSkeleton12 w37_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w37_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w37_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w37_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w37_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w37_7 28 (by decide +kernel))
private def w37_8 : List Int := [-1,-6,-1,6,6,1,-6,1,1,-6,-1,-1]
private theorem k37_8 : ClosedSkeleton12 w37_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w37_9 : List Int := [6,1,1,-6,-1,-6,-6,1,1,-6,-1,-1]
private theorem k37_9 : ClosedSkeleton12 w37_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w37_10 : List Int := [6,1,1,6,-1,-6,-6,1,1,-6,-1,-1]
private theorem k37_10 : ClosedSkeleton12 w37_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w37_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w37_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w37_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w37_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w37_10 28 (by decide +kernel))
private def w37_11 : List Int := [6,6,6,6,1,-6,-6,1,1,-6,-1,-1]
private theorem k37_11 : ClosedSkeleton12 w37_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w37_12 : List Int := [1,6,-1,-1,-6,-6,-6,1,1,-6,-1,-1]
private theorem k37_12 : ClosedSkeleton12 w37_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket37 : List (List Int) := [w37_0,w37_1,w37_2,w37_3,w37_4,w37_5,w37_6,w37_7,w37_8,w37_9,w37_10,w37_11,w37_12]
private theorem cov37 : dfaShardWords suffix37 6 = bucket37 := by decide +kernel
theorem close37 (v : List Int) (hv : v ∈ dfaShardWords suffix37 6) : ClosedSkeleton12 v := by
  rw [cov37] at hv
  simp only [bucket37,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k37_0
  · exact hv.symm ▸ k37_1
  · exact hv.symm ▸ k37_2
  · exact hv.symm ▸ k37_3
  · exact hv.symm ▸ k37_4
  · exact hv.symm ▸ k37_5
  · exact hv.symm ▸ k37_6
  · exact hv.symm ▸ k37_7
  · exact hv.symm ▸ k37_8
  · exact hv.symm ▸ k37_9
  · exact hv.symm ▸ k37_10
  · exact hv.symm ▸ k37_11
  · exact hv.symm ▸ k37_12
#print axioms close37
end AK3.Cost13.Batch
