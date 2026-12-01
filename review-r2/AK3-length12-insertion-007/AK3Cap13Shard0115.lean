import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix115 : List Int := [1,6,1,1,-6,-1]
private def w115_0 : List Int := [-6,1,-6,1,1,1,1,6,1,1,-6,-1]
private theorem k115_0 : ClosedSkeleton12 w115_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w115_1 : List Int := [-6,-6,1,-6,1,1,1,6,1,1,-6,-1]
private theorem k115_1 : ClosedSkeleton12 w115_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w115_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w115_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w115_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w115_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w115_1 28 (by decide +kernel))
private def w115_2 : List Int := [1,1,6,-1,-6,1,1,6,1,1,-6,-1]
private theorem k115_2 : ClosedSkeleton12 w115_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w115_3 : List Int := [1,6,-1,-6,-6,1,1,6,1,1,-6,-1]
private theorem k115_3 : ClosedSkeleton12 w115_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w115_4 : List Int := [-1,-1,6,-1,6,1,1,6,1,1,-6,-1]
private theorem k115_4 : ClosedSkeleton12 w115_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w115_5 : List Int := [-1,6,-1,6,6,1,1,6,1,1,-6,-1]
private theorem k115_5 : ClosedSkeleton12 w115_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w115_6 : List Int := [1,1,6,6,-1,-6,1,6,1,1,-6,-1]
private theorem k115_6 : ClosedSkeleton12 w115_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w115_7 : List Int := [-1,6,6,1,1,-6,1,6,1,1,-6,-1]
private theorem k115_7 : ClosedSkeleton12 w115_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w115_8 : List Int := [-6,-6,-6,-6,1,-6,1,6,1,1,-6,-1]
private theorem k115_8 : ClosedSkeleton12 w115_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w115_9 : List Int := [-6,1,6,-1,-6,-6,1,6,1,1,-6,-1]
private theorem k115_9 : ClosedSkeleton12 w115_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w115_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w115_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w115_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w115_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w115_9 28 (by decide +kernel))
private def w115_10 : List Int := [-6,1,6,1,-6,-6,1,6,1,1,-6,-1]
private theorem k115_10 : ClosedSkeleton12 w115_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w115_11 : List Int := [-6,-1,-1,6,-1,6,1,6,1,1,-6,-1]
private theorem k115_11 : ClosedSkeleton12 w115_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w115_12 : List Int := [-6,-1,-1,6,1,6,1,6,1,1,-6,-1]
private theorem k115_12 : ClosedSkeleton12 w115_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w115_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w115_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w115_12 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w115_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w115_12 28 (by decide +kernel))
private def w115_13 : List Int := [-1,-6,1,1,6,6,1,6,1,1,-6,-1]
private theorem k115_13 : ClosedSkeleton12 w115_13 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w115_13 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w115_13 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w115_13 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w115_13 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w115_13 28 (by decide +kernel))
def bucket115 : List (List Int) := [w115_0,w115_1,w115_2,w115_3,w115_4,w115_5,w115_6,w115_7,w115_8,w115_9,w115_10,w115_11,w115_12,w115_13]
private theorem cov115 : dfaShardWords suffix115 6 = bucket115 := by decide +kernel
theorem close115 (v : List Int) (hv : v ∈ dfaShardWords suffix115 6) : ClosedSkeleton12 v := by
  rw [cov115] at hv
  simp only [bucket115,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k115_0
  · exact hv.symm ▸ k115_1
  · exact hv.symm ▸ k115_2
  · exact hv.symm ▸ k115_3
  · exact hv.symm ▸ k115_4
  · exact hv.symm ▸ k115_5
  · exact hv.symm ▸ k115_6
  · exact hv.symm ▸ k115_7
  · exact hv.symm ▸ k115_8
  · exact hv.symm ▸ k115_9
  · exact hv.symm ▸ k115_10
  · exact hv.symm ▸ k115_11
  · exact hv.symm ▸ k115_12
  · exact hv.symm ▸ k115_13
#print axioms close115
end AK3.Cost13.Batch
