import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix762 : List Int := [-1,6,-1,-6,-1,6]
private def w762_0 : List Int := [1,-6,-1,-1,-1,-1,-1,6,-1,-6,-1,6]
private theorem k762_0 : ClosedSkeleton12 w762_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w762_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w762_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w762_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w762_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w762_0 28 (by decide +kernel))
private def w762_1 : List Int := [-6,-6,-6,1,-6,-1,-1,6,-1,-6,-1,6]
private theorem k762_1 : ClosedSkeleton12 w762_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w762_2 : List Int := [6,6,6,1,-6,-1,-1,6,-1,-6,-1,6]
private theorem k762_2 : ClosedSkeleton12 w762_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w762_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w762_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w762_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w762_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w762_2 28 (by decide +kernel))
private def w762_3 : List Int := [-1,-1,-1,-1,-1,-6,-1,6,-1,-6,-1,6]
private theorem k762_3 : ClosedSkeleton12 w762_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w762_4 : List Int := [-6,1,1,6,-1,-6,-1,6,-1,-6,-1,6]
private theorem k762_4 : ClosedSkeleton12 w762_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w762_5 : List Int := [6,1,6,-1,-6,-6,-1,6,-1,-6,-1,6]
private theorem k762_5 : ClosedSkeleton12 w762_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w762_6 : List Int := [6,-1,-1,6,-1,6,-1,6,-1,-6,-1,6]
private theorem k762_6 : ClosedSkeleton12 w762_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w762_7 : List Int := [-6,-1,6,-1,6,6,-1,6,-1,-6,-1,6]
private theorem k762_7 : ClosedSkeleton12 w762_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w762_8 : List Int := [1,6,6,6,6,6,-1,6,-1,-6,-1,6]
private theorem k762_8 : ClosedSkeleton12 w762_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket762 : List (List Int) := [w762_0,w762_1,w762_2,w762_3,w762_4,w762_5,w762_6,w762_7,w762_8]
private theorem cov762 : dfaShardWords suffix762 6 = bucket762 := by decide +kernel
theorem close762 (v : List Int) (hv : v ∈ dfaShardWords suffix762 6) : ClosedSkeleton12 v := by
  rw [cov762] at hv
  simp only [bucket762,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k762_0
  · exact hv.symm ▸ k762_1
  · exact hv.symm ▸ k762_2
  · exact hv.symm ▸ k762_3
  · exact hv.symm ▸ k762_4
  · exact hv.symm ▸ k762_5
  · exact hv.symm ▸ k762_6
  · exact hv.symm ▸ k762_7
  · exact hv.symm ▸ k762_8
#print axioms close762
end AK3.Cost13.Batch
