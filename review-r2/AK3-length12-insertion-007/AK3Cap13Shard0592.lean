import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix592 : List Int := [1,6,6,1,1,-6]
private def w592_0 : List Int := [-1,-6,-6,1,1,1,1,6,6,1,1,-6]
private theorem k592_0 : ClosedSkeleton12 w592_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w592_1 : List Int := [1,6,1,1,-6,1,1,6,6,1,1,-6]
private theorem k592_1 : ClosedSkeleton12 w592_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w592_2 : List Int := [6,1,6,1,-6,1,1,6,6,1,1,-6]
private theorem k592_2 : ClosedSkeleton12 w592_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w592_3 : List Int := [-6,1,-6,-1,6,1,1,6,6,1,1,-6]
private theorem k592_3 : ClosedSkeleton12 w592_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w592_4 : List Int := [6,1,-6,1,6,1,1,6,6,1,1,-6]
private theorem k592_4 : ClosedSkeleton12 w592_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w592_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w592_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w592_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w592_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w592_4 28 (by decide +kernel))
private def w592_5 : List Int := [-6,-1,-1,-1,-1,-6,1,6,6,1,1,-6]
private theorem k592_5 : ClosedSkeleton12 w592_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w592_6 : List Int := [-1,-1,-1,-1,-6,-6,1,6,6,1,1,-6]
private theorem k592_6 : ClosedSkeleton12 w592_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w592_7 : List Int := [-1,-6,1,6,-1,6,1,6,6,1,1,-6]
private theorem k592_7 : ClosedSkeleton12 w592_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w592_8 : List Int := [-6,-6,-6,1,1,6,1,6,6,1,1,-6]
private theorem k592_8 : ClosedSkeleton12 w592_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w592_9 : List Int := [6,6,6,1,1,6,1,6,6,1,1,-6]
private theorem k592_9 : ClosedSkeleton12 w592_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w592_10 : List Int := [1,-6,-1,6,1,6,1,6,6,1,1,-6]
private theorem k592_10 : ClosedSkeleton12 w592_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w592_11 : List Int := [1,-6,1,6,1,6,1,6,6,1,1,-6]
private theorem k592_11 : ClosedSkeleton12 w592_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w592_12 : List Int := [6,6,1,1,6,6,1,6,6,1,1,-6]
private theorem k592_12 : ClosedSkeleton12 w592_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w592_13 : List Int := [1,1,6,6,6,6,1,6,6,1,1,-6]
private theorem k592_13 : ClosedSkeleton12 w592_13 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w592_13 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w592_13 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w592_13 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w592_13 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w592_13 28 (by decide +kernel))
def bucket592 : List (List Int) := [w592_0,w592_1,w592_2,w592_3,w592_4,w592_5,w592_6,w592_7,w592_8,w592_9,w592_10,w592_11,w592_12,w592_13]
private theorem cov592 : dfaShardWords suffix592 6 = bucket592 := by decide +kernel
theorem close592 (v : List Int) (hv : v ∈ dfaShardWords suffix592 6) : ClosedSkeleton12 v := by
  rw [cov592] at hv
  simp only [bucket592,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k592_0
  · exact hv.symm ▸ k592_1
  · exact hv.symm ▸ k592_2
  · exact hv.symm ▸ k592_3
  · exact hv.symm ▸ k592_4
  · exact hv.symm ▸ k592_5
  · exact hv.symm ▸ k592_6
  · exact hv.symm ▸ k592_7
  · exact hv.symm ▸ k592_8
  · exact hv.symm ▸ k592_9
  · exact hv.symm ▸ k592_10
  · exact hv.symm ▸ k592_11
  · exact hv.symm ▸ k592_12
  · exact hv.symm ▸ k592_13
#print axioms close592
end AK3.Cost13.Batch
