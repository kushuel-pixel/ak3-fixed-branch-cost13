import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix819 : List Int := [-1,-1,-6,1,1,6]
private def w819_0 : List Int := [-6,-1,6,-1,-1,-1,-1,-1,-6,1,1,6]
private theorem k819_0 : ClosedSkeleton12 w819_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w819_1 : List Int := [1,-6,-6,-6,-1,-1,-1,-1,-6,1,1,6]
private theorem k819_1 : ClosedSkeleton12 w819_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w819_2 : List Int := [1,6,6,6,-1,-1,-1,-1,-6,1,1,6]
private theorem k819_2 : ClosedSkeleton12 w819_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w819_3 : List Int := [6,-1,-1,-1,-6,-1,-1,-1,-6,1,1,6]
private theorem k819_3 : ClosedSkeleton12 w819_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w819_4 : List Int := [6,1,1,1,-6,-1,-1,-1,-6,1,1,6]
private theorem k819_4 : ClosedSkeleton12 w819_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w819_5 : List Int := [-1,-6,1,-6,-6,-1,-1,-1,-6,1,1,6]
private theorem k819_5 : ClosedSkeleton12 w819_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w819_6 : List Int := [-6,-1,-1,-1,6,-1,-1,-1,-6,1,1,6]
private theorem k819_6 : ClosedSkeleton12 w819_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w819_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w819_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w819_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w819_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w819_6 28 (by decide +kernel))
private def w819_7 : List Int := [-6,1,1,1,6,-1,-1,-1,-6,1,1,6]
private theorem k819_7 : ClosedSkeleton12 w819_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w819_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w819_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w819_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w819_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w819_7 28 (by decide +kernel))
private def w819_8 : List Int := [1,1,-6,1,6,-1,-1,-1,-6,1,1,6]
private theorem k819_8 : ClosedSkeleton12 w819_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w819_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w819_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w819_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w819_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w819_8 28 (by decide +kernel))
private def w819_9 : List Int := [-6,-6,-6,-6,-1,6,-1,-1,-6,1,1,6]
private theorem k819_9 : ClosedSkeleton12 w819_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket819 : List (List Int) := [w819_0,w819_1,w819_2,w819_3,w819_4,w819_5,w819_6,w819_7,w819_8,w819_9]
private theorem cov819 : dfaShardWords suffix819 6 = bucket819 := by decide +kernel
theorem close819 (v : List Int) (hv : v ∈ dfaShardWords suffix819 6) : ClosedSkeleton12 v := by
  rw [cov819] at hv
  simp only [bucket819,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k819_0
  · exact hv.symm ▸ k819_1
  · exact hv.symm ▸ k819_2
  · exact hv.symm ▸ k819_3
  · exact hv.symm ▸ k819_4
  · exact hv.symm ▸ k819_5
  · exact hv.symm ▸ k819_6
  · exact hv.symm ▸ k819_7
  · exact hv.symm ▸ k819_8
  · exact hv.symm ▸ k819_9
#print axioms close819
end AK3.Cost13.Batch
