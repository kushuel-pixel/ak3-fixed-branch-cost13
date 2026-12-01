import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix32 : List Int := [-6,-6,-1,-6,-1,-1]
private def w32_0 : List Int := [6,6,6,6,-1,-1,-6,-6,-1,-6,-1,-1]
private theorem k32_0 : ClosedSkeleton12 w32_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w32_1 : List Int := [-6,-6,-1,-6,-6,-1,-6,-6,-1,-6,-1,-1]
private theorem k32_1 : ClosedSkeleton12 w32_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w32_2 : List Int := [-6,-6,-1,6,6,-1,-6,-6,-1,-6,-1,-1]
private theorem k32_2 : ClosedSkeleton12 w32_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w32_3 : List Int := [-6,-6,1,1,1,1,-6,-6,-1,-6,-1,-1]
private theorem k32_3 : ClosedSkeleton12 w32_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w32_4 : List Int := [6,1,1,-6,1,1,-6,-6,-1,-6,-1,-1]
private theorem k32_4 : ClosedSkeleton12 w32_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w32_5 : List Int := [6,1,1,6,1,1,-6,-6,-1,-6,-1,-1]
private theorem k32_5 : ClosedSkeleton12 w32_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w32_6 : List Int := [-1,-6,-1,-1,-6,1,-6,-6,-1,-6,-1,-1]
private theorem k32_6 : ClosedSkeleton12 w32_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w32_7 : List Int := [-1,-1,-1,-6,-6,1,-6,-6,-1,-6,-1,-1]
private theorem k32_7 : ClosedSkeleton12 w32_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w32_8 : List Int := [1,1,1,-6,-6,1,-6,-6,-1,-6,-1,-1]
private theorem k32_8 : ClosedSkeleton12 w32_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w32_9 : List Int := [-6,-1,6,1,6,1,-6,-6,-1,-6,-1,-1]
private theorem k32_9 : ClosedSkeleton12 w32_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w32_10 : List Int := [-1,-1,6,-1,-1,-6,-6,-6,-1,-6,-1,-1]
private theorem k32_10 : ClosedSkeleton12 w32_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w32_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w32_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w32_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w32_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w32_10 28 (by decide +kernel))
private def w32_11 : List Int := [-1,6,-1,6,-1,-6,-6,-6,-1,-6,-1,-1]
private theorem k32_11 : ClosedSkeleton12 w32_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w32_12 : List Int := [1,-6,-1,-6,1,-6,-6,-6,-1,-6,-1,-1]
private theorem k32_12 : ClosedSkeleton12 w32_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w32_13 : List Int := [1,-6,1,-6,1,-6,-6,-6,-1,-6,-1,-1]
private theorem k32_13 : ClosedSkeleton12 w32_13 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w32_13 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w32_13 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w32_13 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w32_13 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w32_13 28 (by decide +kernel))
private def w32_14 : List Int := [6,-1,-1,-6,-6,-6,-6,-6,-1,-6,-1,-1]
private theorem k32_14 : ClosedSkeleton12 w32_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket32 : List (List Int) := [w32_0,w32_1,w32_2,w32_3,w32_4,w32_5,w32_6,w32_7,w32_8,w32_9,w32_10,w32_11,w32_12,w32_13,w32_14]
private theorem cov32 : dfaShardWords suffix32 6 = bucket32 := by decide +kernel
theorem close32 (v : List Int) (hv : v ∈ dfaShardWords suffix32 6) : ClosedSkeleton12 v := by
  rw [cov32] at hv
  simp only [bucket32,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k32_0
  · exact hv.symm ▸ k32_1
  · exact hv.symm ▸ k32_2
  · exact hv.symm ▸ k32_3
  · exact hv.symm ▸ k32_4
  · exact hv.symm ▸ k32_5
  · exact hv.symm ▸ k32_6
  · exact hv.symm ▸ k32_7
  · exact hv.symm ▸ k32_8
  · exact hv.symm ▸ k32_9
  · exact hv.symm ▸ k32_10
  · exact hv.symm ▸ k32_11
  · exact hv.symm ▸ k32_12
  · exact hv.symm ▸ k32_13
  · exact hv.symm ▸ k32_14
#print axioms close32
end AK3.Cost13.Batch
