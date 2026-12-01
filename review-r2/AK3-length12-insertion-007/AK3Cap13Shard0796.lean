import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix796 : List Int := [1,-6,1,6,-1,6]
private def w796_0 : List Int := [-6,-6,-1,-6,1,1,1,-6,1,6,-1,6]
private theorem k796_0 : ClosedSkeleton12 w796_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w796_1 : List Int := [-6,-6,-1,6,1,1,1,-6,1,6,-1,6]
private theorem k796_1 : ClosedSkeleton12 w796_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w796_2 : List Int := [-6,-1,-1,-1,-6,1,1,-6,1,6,-1,6]
private theorem k796_2 : ClosedSkeleton12 w796_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w796_3 : List Int := [-6,1,1,1,-6,1,1,-6,1,6,-1,6]
private theorem k796_3 : ClosedSkeleton12 w796_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w796_4 : List Int := [1,1,-6,1,-6,1,1,-6,1,6,-1,6]
private theorem k796_4 : ClosedSkeleton12 w796_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w796_5 : List Int := [-1,-6,1,6,6,1,1,-6,1,6,-1,6]
private theorem k796_5 : ClosedSkeleton12 w796_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w796_6 : List Int := [1,-6,-6,-1,-1,-6,1,-6,1,6,-1,6]
private theorem k796_6 : ClosedSkeleton12 w796_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w796_7 : List Int := [-1,-1,-6,-6,1,-6,1,-6,1,6,-1,6]
private theorem k796_7 : ClosedSkeleton12 w796_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w796_8 : List Int := [-6,1,-6,1,-6,-6,1,-6,1,6,-1,6]
private theorem k796_8 : ClosedSkeleton12 w796_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w796_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w796_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w796_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w796_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w796_8 28 (by decide +kernel))
private def w796_9 : List Int := [-6,-6,1,-6,-6,-6,1,-6,1,6,-1,6]
private theorem k796_9 : ClosedSkeleton12 w796_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w796_10 : List Int := [-6,-1,-1,-6,1,6,1,-6,1,6,-1,6]
private theorem k796_10 : ClosedSkeleton12 w796_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w796_11 : List Int := [1,6,-1,-1,6,6,1,-6,1,6,-1,6]
private theorem k796_11 : ClosedSkeleton12 w796_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w796_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w796_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w796_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w796_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w796_11 28 (by decide +kernel))
private def w796_12 : List Int := [-6,-6,1,6,6,6,1,-6,1,6,-1,6]
private theorem k796_12 : ClosedSkeleton12 w796_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w796_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w796_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w796_12 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w796_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w796_12 28 (by decide +kernel))
def bucket796 : List (List Int) := [w796_0,w796_1,w796_2,w796_3,w796_4,w796_5,w796_6,w796_7,w796_8,w796_9,w796_10,w796_11,w796_12]
private theorem cov796 : dfaShardWords suffix796 6 = bucket796 := by decide +kernel
theorem close796 (v : List Int) (hv : v ∈ dfaShardWords suffix796 6) : ClosedSkeleton12 v := by
  rw [cov796] at hv
  simp only [bucket796,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k796_0
  · exact hv.symm ▸ k796_1
  · exact hv.symm ▸ k796_2
  · exact hv.symm ▸ k796_3
  · exact hv.symm ▸ k796_4
  · exact hv.symm ▸ k796_5
  · exact hv.symm ▸ k796_6
  · exact hv.symm ▸ k796_7
  · exact hv.symm ▸ k796_8
  · exact hv.symm ▸ k796_9
  · exact hv.symm ▸ k796_10
  · exact hv.symm ▸ k796_11
  · exact hv.symm ▸ k796_12
#print axioms close796
end AK3.Cost13.Batch
