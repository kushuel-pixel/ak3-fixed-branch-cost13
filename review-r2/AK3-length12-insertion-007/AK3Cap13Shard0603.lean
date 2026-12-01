import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix603 : List Int := [1,1,1,-6,1,-6]
private def w603_0 : List Int := [1,-6,-1,-6,1,1,1,1,1,-6,1,-6]
private theorem k603_0 : ClosedSkeleton12 w603_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w603_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w603_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w603_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w603_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w603_0 28 (by decide +kernel))
private def w603_1 : List Int := [1,-6,1,-6,1,1,1,1,1,-6,1,-6]
private theorem k603_1 : ClosedSkeleton12 w603_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w603_2 : List Int := [6,-1,-1,-6,-6,1,1,1,1,-6,1,-6]
private theorem k603_2 : ClosedSkeleton12 w603_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w603_3 : List Int := [-6,-6,-1,-1,6,1,1,1,1,-6,1,-6]
private theorem k603_3 : ClosedSkeleton12 w603_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w603_4 : List Int := [6,1,-6,-1,-1,-6,1,1,1,-6,1,-6]
private theorem k603_4 : ClosedSkeleton12 w603_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w603_5 : List Int := [6,6,1,-6,-1,-6,1,1,1,-6,1,-6]
private theorem k603_5 : ClosedSkeleton12 w603_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w603_6 : List Int := [-6,1,-6,1,1,-6,1,1,1,-6,1,-6]
private theorem k603_6 : ClosedSkeleton12 w603_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w603_7 : List Int := [-6,-6,1,-6,1,-6,1,1,1,-6,1,-6]
private theorem k603_7 : ClosedSkeleton12 w603_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w603_8 : List Int := [1,1,6,-1,-6,-6,1,1,1,-6,1,-6]
private theorem k603_8 : ClosedSkeleton12 w603_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w603_9 : List Int := [1,6,-1,-6,-6,-6,1,1,1,-6,1,-6]
private theorem k603_9 : ClosedSkeleton12 w603_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w603_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w603_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w603_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w603_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w603_9 28 (by decide +kernel))
private def w603_10 : List Int := [6,6,-1,-6,-1,6,1,1,1,-6,1,-6]
private theorem k603_10 : ClosedSkeleton12 w603_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w603_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w603_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w603_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w603_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w603_10 28 (by decide +kernel))
private def w603_11 : List Int := [-6,-1,-6,1,1,6,1,1,1,-6,1,-6]
private theorem k603_11 : ClosedSkeleton12 w603_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w603_12 : List Int := [1,6,-1,6,6,6,1,1,1,-6,1,-6]
private theorem k603_12 : ClosedSkeleton12 w603_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket603 : List (List Int) := [w603_0,w603_1,w603_2,w603_3,w603_4,w603_5,w603_6,w603_7,w603_8,w603_9,w603_10,w603_11,w603_12]
private theorem cov603 : dfaShardWords suffix603 6 = bucket603 := by decide +kernel
theorem close603 (v : List Int) (hv : v ∈ dfaShardWords suffix603 6) : ClosedSkeleton12 v := by
  rw [cov603] at hv
  simp only [bucket603,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k603_0
  · exact hv.symm ▸ k603_1
  · exact hv.symm ▸ k603_2
  · exact hv.symm ▸ k603_3
  · exact hv.symm ▸ k603_4
  · exact hv.symm ▸ k603_5
  · exact hv.symm ▸ k603_6
  · exact hv.symm ▸ k603_7
  · exact hv.symm ▸ k603_8
  · exact hv.symm ▸ k603_9
  · exact hv.symm ▸ k603_10
  · exact hv.symm ▸ k603_11
  · exact hv.symm ▸ k603_12
#print axioms close603
end AK3.Cost13.Batch
