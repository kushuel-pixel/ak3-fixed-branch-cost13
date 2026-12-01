import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix418 : List Int := [-6,1,-6,-1,6,1]
private def w418_0 : List Int := [-6,-6,-1,-6,-1,-1,-6,1,-6,-1,6,1]
private theorem k418_0 : ClosedSkeleton12 w418_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w418_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w418_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w418_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w418_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w418_0 28 (by decide +kernel))
private def w418_1 : List Int := [-6,-6,-1,6,-1,-1,-6,1,-6,-1,6,1]
private theorem k418_1 : ClosedSkeleton12 w418_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w418_2 : List Int := [-1,-1,6,1,-6,-1,-6,1,-6,-1,6,1]
private theorem k418_2 : ClosedSkeleton12 w418_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w418_3 : List Int := [6,1,-6,-6,-6,-1,-6,1,-6,-1,6,1]
private theorem k418_3 : ClosedSkeleton12 w418_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w418_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w418_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w418_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w418_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w418_3 28 (by decide +kernel))
private def w418_4 : List Int := [1,6,1,6,6,-1,-6,1,-6,-1,6,1]
private theorem k418_4 : ClosedSkeleton12 w418_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w418_5 : List Int := [6,1,6,6,6,-1,-6,1,-6,-1,6,1]
private theorem k418_5 : ClosedSkeleton12 w418_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w418_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w418_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w418_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w418_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w418_5 28 (by decide +kernel))
private def w418_6 : List Int := [6,-1,-6,-6,-6,1,-6,1,-6,-1,6,1]
private theorem k418_6 : ClosedSkeleton12 w418_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w418_7 : List Int := [6,-1,6,6,6,1,-6,1,-6,-1,6,1]
private theorem k418_7 : ClosedSkeleton12 w418_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w418_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w418_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w418_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w418_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w418_7 28 (by decide +kernel))
private def w418_8 : List Int := [6,6,-1,-1,-1,-6,-6,1,-6,-1,6,1]
private theorem k418_8 : ClosedSkeleton12 w418_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w418_9 : List Int := [-1,6,6,-1,-1,-6,-6,1,-6,-1,6,1]
private theorem k418_9 : ClosedSkeleton12 w418_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w418_10 : List Int := [6,6,1,1,1,-6,-6,1,-6,-1,6,1]
private theorem k418_10 : ClosedSkeleton12 w418_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w418_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w418_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w418_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w418_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w418_10 28 (by decide +kernel))
private def w418_11 : List Int := [1,1,6,6,1,-6,-6,1,-6,-1,6,1]
private theorem k418_11 : ClosedSkeleton12 w418_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w418_12 : List Int := [-6,-1,6,1,-6,-6,-6,1,-6,-1,6,1]
private theorem k418_12 : ClosedSkeleton12 w418_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket418 : List (List Int) := [w418_0,w418_1,w418_2,w418_3,w418_4,w418_5,w418_6,w418_7,w418_8,w418_9,w418_10,w418_11,w418_12]
private theorem cov418 : dfaShardWords suffix418 6 = bucket418 := by decide +kernel
theorem close418 (v : List Int) (hv : v ∈ dfaShardWords suffix418 6) : ClosedSkeleton12 v := by
  rw [cov418] at hv
  simp only [bucket418,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k418_0
  · exact hv.symm ▸ k418_1
  · exact hv.symm ▸ k418_2
  · exact hv.symm ▸ k418_3
  · exact hv.symm ▸ k418_4
  · exact hv.symm ▸ k418_5
  · exact hv.symm ▸ k418_6
  · exact hv.symm ▸ k418_7
  · exact hv.symm ▸ k418_8
  · exact hv.symm ▸ k418_9
  · exact hv.symm ▸ k418_10
  · exact hv.symm ▸ k418_11
  · exact hv.symm ▸ k418_12
#print axioms close418
end AK3.Cost13.Batch
