import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix284 : List Int := [-6,-6,1,-6,1,1]
private def w284_0 : List Int := [-6,-6,-1,-1,-1,-1,-6,-6,1,-6,1,1]
private theorem k284_0 : ClosedSkeleton12 w284_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w284_1 : List Int := [-1,-6,-1,-1,-6,-1,-6,-6,1,-6,1,1]
private theorem k284_1 : ClosedSkeleton12 w284_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w284_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w284_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w284_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w284_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w284_1 28 (by decide +kernel))
private def w284_2 : List Int := [-1,-1,-1,-6,-6,-1,-6,-6,1,-6,1,1]
private theorem k284_2 : ClosedSkeleton12 w284_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w284_3 : List Int := [1,1,1,-6,-6,-1,-6,-6,1,-6,1,1]
private theorem k284_3 : ClosedSkeleton12 w284_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w284_4 : List Int := [-6,-1,6,1,6,-1,-6,-6,1,-6,1,1]
private theorem k284_4 : ClosedSkeleton12 w284_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w284_5 : List Int := [6,6,6,6,1,1,-6,-6,1,-6,1,1]
private theorem k284_5 : ClosedSkeleton12 w284_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w284_6 : List Int := [1,6,-1,-1,-6,1,-6,-6,1,-6,1,1]
private theorem k284_6 : ClosedSkeleton12 w284_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w284_7 : List Int := [-6,1,-6,1,6,1,-6,-6,1,-6,1,1]
private theorem k284_7 : ClosedSkeleton12 w284_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w284_8 : List Int := [6,-1,-1,-1,-1,-6,-6,-6,1,-6,1,1]
private theorem k284_8 : ClosedSkeleton12 w284_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w284_9 : List Int := [-1,-6,1,-6,-1,-6,-6,-6,1,-6,1,1]
private theorem k284_9 : ClosedSkeleton12 w284_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w284_10 : List Int := [1,6,1,-6,1,-6,-6,-6,1,-6,1,1]
private theorem k284_10 : ClosedSkeleton12 w284_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w284_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w284_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w284_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w284_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w284_10 28 (by decide +kernel))
private def w284_11 : List Int := [-6,-6,1,1,-6,-6,-6,-6,1,-6,1,1]
private theorem k284_11 : ClosedSkeleton12 w284_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w284_12 : List Int := [6,1,1,-6,-6,-6,-6,-6,1,-6,1,1]
private theorem k284_12 : ClosedSkeleton12 w284_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w284_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w284_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w284_12 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w284_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w284_12 28 (by decide +kernel))
def bucket284 : List (List Int) := [w284_0,w284_1,w284_2,w284_3,w284_4,w284_5,w284_6,w284_7,w284_8,w284_9,w284_10,w284_11,w284_12]
private theorem cov284 : dfaShardWords suffix284 6 = bucket284 := by decide +kernel
theorem close284 (v : List Int) (hv : v ∈ dfaShardWords suffix284 6) : ClosedSkeleton12 v := by
  rw [cov284] at hv
  simp only [bucket284,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k284_0
  · exact hv.symm ▸ k284_1
  · exact hv.symm ▸ k284_2
  · exact hv.symm ▸ k284_3
  · exact hv.symm ▸ k284_4
  · exact hv.symm ▸ k284_5
  · exact hv.symm ▸ k284_6
  · exact hv.symm ▸ k284_7
  · exact hv.symm ▸ k284_8
  · exact hv.symm ▸ k284_9
  · exact hv.symm ▸ k284_10
  · exact hv.symm ▸ k284_11
  · exact hv.symm ▸ k284_12
#print axioms close284
end AK3.Cost13.Batch
