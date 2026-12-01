import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix942 : List Int := [-1,6,6,1,6,6]
private def w942_0 : List Int := [1,6,6,-1,-1,-6,-1,6,6,1,6,6]
private theorem k942_0 : ClosedSkeleton12 w942_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w942_1 : List Int := [-1,-1,6,6,-1,-6,-1,6,6,1,6,6]
private theorem k942_1 : ClosedSkeleton12 w942_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w942_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w942_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w942_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w942_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w942_1 28 (by decide +kernel))
private def w942_2 : List Int := [1,6,6,1,1,-6,-1,6,6,1,6,6]
private theorem k942_2 : ClosedSkeleton12 w942_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w942_3 : List Int := [-1,-1,6,6,1,-6,-1,6,6,1,6,6]
private theorem k942_3 : ClosedSkeleton12 w942_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w942_4 : List Int := [-6,-1,6,-1,-6,-6,-1,6,6,1,6,6]
private theorem k942_4 : ClosedSkeleton12 w942_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w942_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w942_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w942_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w942_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w942_4 28 (by decide +kernel))
private def w942_5 : List Int := [1,-6,-6,-6,-6,-6,-1,6,6,1,6,6]
private theorem k942_5 : ClosedSkeleton12 w942_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w942_6 : List Int := [-1,-1,-1,-1,-1,6,-1,6,6,1,6,6]
private theorem k942_6 : ClosedSkeleton12 w942_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w942_7 : List Int := [-6,1,1,6,-1,6,-1,6,6,1,6,6]
private theorem k942_7 : ClosedSkeleton12 w942_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w942_8 : List Int := [1,-6,-1,-1,6,6,-1,6,6,1,6,6]
private theorem k942_8 : ClosedSkeleton12 w942_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w942_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w942_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w942_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w942_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w942_8 28 (by decide +kernel))
private def w942_9 : List Int := [1,-6,1,1,6,6,-1,6,6,1,6,6]
private theorem k942_9 : ClosedSkeleton12 w942_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket942 : List (List Int) := [w942_0,w942_1,w942_2,w942_3,w942_4,w942_5,w942_6,w942_7,w942_8,w942_9]
private theorem cov942 : dfaShardWords suffix942 6 = bucket942 := by decide +kernel
theorem close942 (v : List Int) (hv : v ∈ dfaShardWords suffix942 6) : ClosedSkeleton12 v := by
  rw [cov942] at hv
  simp only [bucket942,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k942_0
  · exact hv.symm ▸ k942_1
  · exact hv.symm ▸ k942_2
  · exact hv.symm ▸ k942_3
  · exact hv.symm ▸ k942_4
  · exact hv.symm ▸ k942_5
  · exact hv.symm ▸ k942_6
  · exact hv.symm ▸ k942_7
  · exact hv.symm ▸ k942_8
  · exact hv.symm ▸ k942_9
#print axioms close942
end AK3.Cost13.Batch
