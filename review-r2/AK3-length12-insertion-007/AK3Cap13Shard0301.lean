import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix301 : List Int := [1,-6,-1,6,1,1]
private def w301_0 : List Int := [-6,1,-6,-6,1,1,1,-6,-1,6,1,1]
private theorem k301_0 : ClosedSkeleton12 w301_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w301_1 : List Int := [-1,-6,-1,6,1,1,1,-6,-1,6,1,1]
private theorem k301_1 : ClosedSkeleton12 w301_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w301_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w301_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w301_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w301_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w301_1 28 (by decide +kernel))
private def w301_2 : List Int := [-6,-1,-1,-6,-6,1,1,-6,-1,6,1,1]
private theorem k301_2 : ClosedSkeleton12 w301_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w301_3 : List Int := [6,6,-1,-1,6,1,1,-6,-1,6,1,1]
private theorem k301_3 : ClosedSkeleton12 w301_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w301_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w301_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w301_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w301_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w301_3 28 (by decide +kernel))
private def w301_4 : List Int := [-1,6,6,-1,6,1,1,-6,-1,6,1,1]
private theorem k301_4 : ClosedSkeleton12 w301_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w301_5 : List Int := [-6,-6,1,-6,-1,-6,1,-6,-1,6,1,1]
private theorem k301_5 : ClosedSkeleton12 w301_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w301_6 : List Int := [6,1,-6,1,1,-6,1,-6,-1,6,1,1]
private theorem k301_6 : ClosedSkeleton12 w301_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w301_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w301_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w301_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w301_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w301_6 28 (by decide +kernel))
private def w301_7 : List Int := [1,1,-6,-1,-6,-6,1,-6,-1,6,1,1]
private theorem k301_7 : ClosedSkeleton12 w301_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w301_8 : List Int := [-1,-1,-1,-6,1,6,1,-6,-1,6,1,1]
private theorem k301_8 : ClosedSkeleton12 w301_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w301_9 : List Int := [1,1,1,-6,1,6,1,-6,-1,6,1,1]
private theorem k301_9 : ClosedSkeleton12 w301_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w301_10 : List Int := [-6,1,6,6,6,6,1,-6,-1,6,1,1]
private theorem k301_10 : ClosedSkeleton12 w301_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w301_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w301_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w301_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w301_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w301_10 28 (by decide +kernel))
def bucket301 : List (List Int) := [w301_0,w301_1,w301_2,w301_3,w301_4,w301_5,w301_6,w301_7,w301_8,w301_9,w301_10]
private theorem cov301 : dfaShardWords suffix301 6 = bucket301 := by decide +kernel
theorem close301 (v : List Int) (hv : v ∈ dfaShardWords suffix301 6) : ClosedSkeleton12 v := by
  rw [cov301] at hv
  simp only [bucket301,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k301_0
  · exact hv.symm ▸ k301_1
  · exact hv.symm ▸ k301_2
  · exact hv.symm ▸ k301_3
  · exact hv.symm ▸ k301_4
  · exact hv.symm ▸ k301_5
  · exact hv.symm ▸ k301_6
  · exact hv.symm ▸ k301_7
  · exact hv.symm ▸ k301_8
  · exact hv.symm ▸ k301_9
  · exact hv.symm ▸ k301_10
#print axioms close301
end AK3.Cost13.Batch
