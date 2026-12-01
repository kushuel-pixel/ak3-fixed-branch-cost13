import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix813 : List Int := [-1,-6,1,1,1,6]
private def w813_0 : List Int := [-6,-6,-6,-1,-1,-1,-1,-6,1,1,1,6]
private theorem k813_0 : ClosedSkeleton12 w813_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w813_1 : List Int := [6,6,6,-1,-1,-1,-1,-6,1,1,1,6]
private theorem k813_1 : ClosedSkeleton12 w813_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w813_2 : List Int := [-6,-1,-6,-6,-1,-1,-1,-6,1,1,1,6]
private theorem k813_2 : ClosedSkeleton12 w813_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w813_3 : List Int := [-1,-1,-6,-6,-6,-1,-1,-6,1,1,1,6]
private theorem k813_3 : ClosedSkeleton12 w813_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w813_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w813_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w813_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w813_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w813_3 28 (by decide +kernel))
private def w813_4 : List Int := [1,6,6,-1,6,-1,-1,-6,1,1,1,6]
private theorem k813_4 : ClosedSkeleton12 w813_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w813_5 : List Int := [1,6,6,1,6,-1,-1,-6,1,1,1,6]
private theorem k813_5 : ClosedSkeleton12 w813_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w813_6 : List Int := [-1,-1,6,6,6,-1,-1,-6,1,1,1,6]
private theorem k813_6 : ClosedSkeleton12 w813_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w813_7 : List Int := [6,-1,-6,-1,-1,-6,-1,-6,1,1,1,6]
private theorem k813_7 : ClosedSkeleton12 w813_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w813_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w813_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w813_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w813_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w813_7 28 (by decide +kernel))
private def w813_8 : List Int := [6,-1,6,-1,-1,-6,-1,-6,1,1,1,6]
private theorem k813_8 : ClosedSkeleton12 w813_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w813_9 : List Int := [-6,-6,-1,-6,1,-6,-1,-6,1,1,1,6]
private theorem k813_9 : ClosedSkeleton12 w813_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w813_10 : List Int := [-6,-6,-1,6,1,-6,-1,-6,1,1,1,6]
private theorem k813_10 : ClosedSkeleton12 w813_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w813_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w813_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w813_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w813_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w813_10 28 (by decide +kernel))
private def w813_11 : List Int := [-6,-1,-1,-1,-6,-6,-1,-6,1,1,1,6]
private theorem k813_11 : ClosedSkeleton12 w813_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w813_12 : List Int := [-6,1,1,1,-6,-6,-1,-6,1,1,1,6]
private theorem k813_12 : ClosedSkeleton12 w813_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w813_13 : List Int := [1,1,-6,1,-6,-6,-1,-6,1,1,1,6]
private theorem k813_13 : ClosedSkeleton12 w813_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w813_14 : List Int := [6,-1,-1,-1,6,6,-1,-6,1,1,1,6]
private theorem k813_14 : ClosedSkeleton12 w813_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w813_15 : List Int := [6,1,1,1,6,6,-1,-6,1,1,1,6]
private theorem k813_15 : ClosedSkeleton12 w813_15 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket813 : List (List Int) := [w813_0,w813_1,w813_2,w813_3,w813_4,w813_5,w813_6,w813_7,w813_8,w813_9,w813_10,w813_11,w813_12,w813_13,w813_14,w813_15]
private theorem cov813 : dfaShardWords suffix813 6 = bucket813 := by decide +kernel
theorem close813 (v : List Int) (hv : v ∈ dfaShardWords suffix813 6) : ClosedSkeleton12 v := by
  rw [cov813] at hv
  simp only [bucket813,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k813_0
  · exact hv.symm ▸ k813_1
  · exact hv.symm ▸ k813_2
  · exact hv.symm ▸ k813_3
  · exact hv.symm ▸ k813_4
  · exact hv.symm ▸ k813_5
  · exact hv.symm ▸ k813_6
  · exact hv.symm ▸ k813_7
  · exact hv.symm ▸ k813_8
  · exact hv.symm ▸ k813_9
  · exact hv.symm ▸ k813_10
  · exact hv.symm ▸ k813_11
  · exact hv.symm ▸ k813_12
  · exact hv.symm ▸ k813_13
  · exact hv.symm ▸ k813_14
  · exact hv.symm ▸ k813_15
#print axioms close813
end AK3.Cost13.Batch
