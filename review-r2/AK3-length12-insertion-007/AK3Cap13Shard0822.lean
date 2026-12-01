import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix822 : List Int := [1,1,-6,1,1,6]
private def w822_0 : List Int := [-1,-6,-6,-6,1,1,1,1,-6,1,1,6]
private theorem k822_0 : ClosedSkeleton12 w822_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w822_1 : List Int := [6,6,-1,6,1,1,1,1,-6,1,1,6]
private theorem k822_1 : ClosedSkeleton12 w822_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w822_2 : List Int := [-1,6,6,6,1,1,1,1,-6,1,1,6]
private theorem k822_2 : ClosedSkeleton12 w822_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w822_3 : List Int := [6,-1,-1,-1,-6,1,1,1,-6,1,1,6]
private theorem k822_3 : ClosedSkeleton12 w822_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w822_4 : List Int := [6,1,1,1,-6,1,1,1,-6,1,1,6]
private theorem k822_4 : ClosedSkeleton12 w822_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w822_5 : List Int := [-1,-6,1,-6,-6,1,1,1,-6,1,1,6]
private theorem k822_5 : ClosedSkeleton12 w822_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w822_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w822_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w822_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w822_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w822_5 28 (by decide +kernel))
private def w822_6 : List Int := [-6,-1,-1,-1,6,1,1,1,-6,1,1,6]
private theorem k822_6 : ClosedSkeleton12 w822_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w822_7 : List Int := [-6,1,1,1,6,1,1,1,-6,1,1,6]
private theorem k822_7 : ClosedSkeleton12 w822_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w822_8 : List Int := [1,1,-6,1,6,1,1,1,-6,1,1,6]
private theorem k822_8 : ClosedSkeleton12 w822_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w822_9 : List Int := [6,-1,-1,6,-1,-6,1,1,-6,1,1,6]
private theorem k822_9 : ClosedSkeleton12 w822_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w822_10 : List Int := [1,-6,-1,-1,-6,-6,1,1,-6,1,1,6]
private theorem k822_10 : ClosedSkeleton12 w822_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w822_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w822_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w822_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w822_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w822_10 28 (by decide +kernel))
private def w822_11 : List Int := [1,-6,1,1,-6,-6,1,1,-6,1,1,6]
private theorem k822_11 : ClosedSkeleton12 w822_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w822_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w822_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w822_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w822_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w822_11 28 (by decide +kernel))
private def w822_12 : List Int := [1,6,6,-1,-1,6,1,1,-6,1,1,6]
private theorem k822_12 : ClosedSkeleton12 w822_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w822_13 : List Int := [-1,-1,6,6,-1,6,1,1,-6,1,1,6]
private theorem k822_13 : ClosedSkeleton12 w822_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w822_14 : List Int := [1,6,6,1,1,6,1,1,-6,1,1,6]
private theorem k822_14 : ClosedSkeleton12 w822_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w822_15 : List Int := [-1,-1,6,6,1,6,1,1,-6,1,1,6]
private theorem k822_15 : ClosedSkeleton12 w822_15 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w822_16 : List Int := [6,1,6,-1,6,6,1,1,-6,1,1,6]
private theorem k822_16 : ClosedSkeleton12 w822_16 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket822 : List (List Int) := [w822_0,w822_1,w822_2,w822_3,w822_4,w822_5,w822_6,w822_7,w822_8,w822_9,w822_10,w822_11,w822_12,w822_13,w822_14,w822_15,w822_16]
private theorem cov822 : dfaShardWords suffix822 6 = bucket822 := by decide +kernel
theorem close822 (v : List Int) (hv : v ∈ dfaShardWords suffix822 6) : ClosedSkeleton12 v := by
  rw [cov822] at hv
  simp only [bucket822,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k822_0
  · exact hv.symm ▸ k822_1
  · exact hv.symm ▸ k822_2
  · exact hv.symm ▸ k822_3
  · exact hv.symm ▸ k822_4
  · exact hv.symm ▸ k822_5
  · exact hv.symm ▸ k822_6
  · exact hv.symm ▸ k822_7
  · exact hv.symm ▸ k822_8
  · exact hv.symm ▸ k822_9
  · exact hv.symm ▸ k822_10
  · exact hv.symm ▸ k822_11
  · exact hv.symm ▸ k822_12
  · exact hv.symm ▸ k822_13
  · exact hv.symm ▸ k822_14
  · exact hv.symm ▸ k822_15
  · exact hv.symm ▸ k822_16
#print axioms close822
end AK3.Cost13.Batch
