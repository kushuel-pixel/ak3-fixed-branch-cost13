import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix355 : List Int := [1,-6,1,1,-6,1]
private def w355_0 : List Int := [-6,1,-6,1,1,1,1,-6,1,1,-6,1]
private theorem k355_0 : ClosedSkeleton12 w355_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w355_1 : List Int := [-6,-6,1,-6,1,1,1,-6,1,1,-6,1]
private theorem k355_1 : ClosedSkeleton12 w355_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w355_2 : List Int := [1,1,6,-1,-6,1,1,-6,1,1,-6,1]
private theorem k355_2 : ClosedSkeleton12 w355_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w355_3 : List Int := [1,6,-1,-6,-6,1,1,-6,1,1,-6,1]
private theorem k355_3 : ClosedSkeleton12 w355_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w355_4 : List Int := [-1,-1,6,-1,6,1,1,-6,1,1,-6,1]
private theorem k355_4 : ClosedSkeleton12 w355_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w355_5 : List Int := [-1,6,-1,6,6,1,1,-6,1,1,-6,1]
private theorem k355_5 : ClosedSkeleton12 w355_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w355_6 : List Int := [1,1,6,6,-1,-6,1,-6,1,1,-6,1]
private theorem k355_6 : ClosedSkeleton12 w355_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w355_7 : List Int := [-1,6,6,1,1,-6,1,-6,1,1,-6,1]
private theorem k355_7 : ClosedSkeleton12 w355_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w355_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w355_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w355_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w355_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w355_7 28 (by decide +kernel))
private def w355_8 : List Int := [-6,-6,-6,-6,1,-6,1,-6,1,1,-6,1]
private theorem k355_8 : ClosedSkeleton12 w355_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w355_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w355_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w355_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w355_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w355_8 28 (by decide +kernel))
private def w355_9 : List Int := [-6,1,6,-1,-6,-6,1,-6,1,1,-6,1]
private theorem k355_9 : ClosedSkeleton12 w355_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w355_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w355_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w355_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w355_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w355_9 28 (by decide +kernel))
private def w355_10 : List Int := [-6,1,6,1,-6,-6,1,-6,1,1,-6,1]
private theorem k355_10 : ClosedSkeleton12 w355_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w355_11 : List Int := [-6,-1,-1,6,-1,6,1,-6,1,1,-6,1]
private theorem k355_11 : ClosedSkeleton12 w355_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w355_12 : List Int := [-6,-1,-1,6,1,6,1,-6,1,1,-6,1]
private theorem k355_12 : ClosedSkeleton12 w355_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w355_13 : List Int := [-1,-6,1,1,6,6,1,-6,1,1,-6,1]
private theorem k355_13 : ClosedSkeleton12 w355_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket355 : List (List Int) := [w355_0,w355_1,w355_2,w355_3,w355_4,w355_5,w355_6,w355_7,w355_8,w355_9,w355_10,w355_11,w355_12,w355_13]
private theorem cov355 : dfaShardWords suffix355 6 = bucket355 := by decide +kernel
theorem close355 (v : List Int) (hv : v ∈ dfaShardWords suffix355 6) : ClosedSkeleton12 v := by
  rw [cov355] at hv
  simp only [bucket355,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k355_0
  · exact hv.symm ▸ k355_1
  · exact hv.symm ▸ k355_2
  · exact hv.symm ▸ k355_3
  · exact hv.symm ▸ k355_4
  · exact hv.symm ▸ k355_5
  · exact hv.symm ▸ k355_6
  · exact hv.symm ▸ k355_7
  · exact hv.symm ▸ k355_8
  · exact hv.symm ▸ k355_9
  · exact hv.symm ▸ k355_10
  · exact hv.symm ▸ k355_11
  · exact hv.symm ▸ k355_12
  · exact hv.symm ▸ k355_13
#print axioms close355
end AK3.Cost13.Batch
