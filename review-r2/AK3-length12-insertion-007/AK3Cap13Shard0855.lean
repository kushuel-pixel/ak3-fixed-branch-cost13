import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix855 : List Int := [-1,-1,-6,-6,1,6]
private def w855_0 : List Int := [6,-1,-1,-6,-1,-1,-1,-1,-6,-6,1,6]
private theorem k855_0 : ClosedSkeleton12 w855_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w855_1 : List Int := [-1,-6,1,1,-6,-1,-1,-1,-6,-6,1,6]
private theorem k855_1 : ClosedSkeleton12 w855_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w855_2 : List Int := [-6,1,6,-1,6,-1,-1,-1,-6,-6,1,6]
private theorem k855_2 : ClosedSkeleton12 w855_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w855_3 : List Int := [-6,1,6,1,6,-1,-1,-1,-6,-6,1,6]
private theorem k855_3 : ClosedSkeleton12 w855_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w855_4 : List Int := [6,6,1,6,6,-1,-1,-1,-6,-6,1,6]
private theorem k855_4 : ClosedSkeleton12 w855_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w855_5 : List Int := [-6,-1,6,6,-1,-6,-1,-1,-6,-6,1,6]
private theorem k855_5 : ClosedSkeleton12 w855_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w855_6 : List Int := [1,1,6,1,1,-6,-1,-1,-6,-6,1,6]
private theorem k855_6 : ClosedSkeleton12 w855_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w855_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w855_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w855_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w855_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w855_6 28 (by decide +kernel))
private def w855_7 : List Int := [-1,6,1,-6,1,-6,-1,-1,-6,-6,1,6]
private theorem k855_7 : ClosedSkeleton12 w855_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w855_8 : List Int := [-1,6,1,6,1,-6,-1,-1,-6,-6,1,6]
private theorem k855_8 : ClosedSkeleton12 w855_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w855_9 : List Int := [1,-6,-6,-1,-6,-6,-1,-1,-6,-6,1,6]
private theorem k855_9 : ClosedSkeleton12 w855_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w855_10 : List Int := [1,-6,-1,-6,-1,6,-1,-1,-6,-6,1,6]
private theorem k855_10 : ClosedSkeleton12 w855_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w855_11 : List Int := [1,-6,1,-6,-1,6,-1,-1,-6,-6,1,6]
private theorem k855_11 : ClosedSkeleton12 w855_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w855_12 : List Int := [-1,-1,6,1,1,6,-1,-1,-6,-6,1,6]
private theorem k855_12 : ClosedSkeleton12 w855_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w855_13 : List Int := [6,1,-6,-6,1,6,-1,-1,-6,-6,1,6]
private theorem k855_13 : ClosedSkeleton12 w855_13 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w855_13 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w855_13 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w855_13 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w855_13 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w855_13 28 (by decide +kernel))
private def w855_14 : List Int := [-1,-6,-6,-1,6,6,-1,-1,-6,-6,1,6]
private theorem k855_14 : ClosedSkeleton12 w855_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket855 : List (List Int) := [w855_0,w855_1,w855_2,w855_3,w855_4,w855_5,w855_6,w855_7,w855_8,w855_9,w855_10,w855_11,w855_12,w855_13,w855_14]
private theorem cov855 : dfaShardWords suffix855 6 = bucket855 := by decide +kernel
theorem close855 (v : List Int) (hv : v ∈ dfaShardWords suffix855 6) : ClosedSkeleton12 v := by
  rw [cov855] at hv
  simp only [bucket855,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k855_0
  · exact hv.symm ▸ k855_1
  · exact hv.symm ▸ k855_2
  · exact hv.symm ▸ k855_3
  · exact hv.symm ▸ k855_4
  · exact hv.symm ▸ k855_5
  · exact hv.symm ▸ k855_6
  · exact hv.symm ▸ k855_7
  · exact hv.symm ▸ k855_8
  · exact hv.symm ▸ k855_9
  · exact hv.symm ▸ k855_10
  · exact hv.symm ▸ k855_11
  · exact hv.symm ▸ k855_12
  · exact hv.symm ▸ k855_13
  · exact hv.symm ▸ k855_14
#print axioms close855
end AK3.Cost13.Batch
