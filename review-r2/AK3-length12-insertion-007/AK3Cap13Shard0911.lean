import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix911 : List Int := [6,-1,6,-1,6,6]
private def w911_0 : List Int := [6,-1,-1,-6,-1,-1,6,-1,6,-1,6,6]
private theorem k911_0 : ClosedSkeleton12 w911_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w911_1 : List Int := [-1,-6,1,1,-6,-1,6,-1,6,-1,6,6]
private theorem k911_1 : ClosedSkeleton12 w911_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w911_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w911_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w911_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w911_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w911_1 28 (by decide +kernel))
private def w911_2 : List Int := [-6,1,6,-1,6,-1,6,-1,6,-1,6,6]
private theorem k911_2 : ClosedSkeleton12 w911_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w911_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w911_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w911_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w911_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w911_2 28 (by decide +kernel))
private def w911_3 : List Int := [-6,1,6,1,6,-1,6,-1,6,-1,6,6]
private theorem k911_3 : ClosedSkeleton12 w911_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w911_4 : List Int := [6,6,1,6,6,-1,6,-1,6,-1,6,6]
private theorem k911_4 : ClosedSkeleton12 w911_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w911_5 : List Int := [-6,-1,-1,-6,1,1,6,-1,6,-1,6,6]
private theorem k911_5 : ClosedSkeleton12 w911_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w911_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w911_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w911_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w911_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w911_5 28 (by decide +kernel))
private def w911_6 : List Int := [6,-1,-6,-1,-6,1,6,-1,6,-1,6,6]
private theorem k911_6 : ClosedSkeleton12 w911_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w911_7 : List Int := [6,-1,6,-1,-6,1,6,-1,6,-1,6,6]
private theorem k911_7 : ClosedSkeleton12 w911_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w911_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w911_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w911_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w911_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w911_7 28 (by decide +kernel))
private def w911_8 : List Int := [1,6,-1,-1,6,1,6,-1,6,-1,6,6]
private theorem k911_8 : ClosedSkeleton12 w911_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w911_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w911_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w911_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w911_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w911_8 28 (by decide +kernel))
private def w911_9 : List Int := [-6,-6,1,6,6,1,6,-1,6,-1,6,6]
private theorem k911_9 : ClosedSkeleton12 w911_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w911_10 : List Int := [1,-6,-1,-6,-1,6,6,-1,6,-1,6,6]
private theorem k911_10 : ClosedSkeleton12 w911_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w911_11 : List Int := [1,-6,1,-6,-1,6,6,-1,6,-1,6,6]
private theorem k911_11 : ClosedSkeleton12 w911_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w911_12 : List Int := [-1,-1,6,1,1,6,6,-1,6,-1,6,6]
private theorem k911_12 : ClosedSkeleton12 w911_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w911_13 : List Int := [6,1,-6,-6,1,6,6,-1,6,-1,6,6]
private theorem k911_13 : ClosedSkeleton12 w911_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w911_14 : List Int := [-1,-6,-6,-1,6,6,6,-1,6,-1,6,6]
private theorem k911_14 : ClosedSkeleton12 w911_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket911 : List (List Int) := [w911_0,w911_1,w911_2,w911_3,w911_4,w911_5,w911_6,w911_7,w911_8,w911_9,w911_10,w911_11,w911_12,w911_13,w911_14]
private theorem cov911 : dfaShardWords suffix911 6 = bucket911 := by decide +kernel
theorem close911 (v : List Int) (hv : v ∈ dfaShardWords suffix911 6) : ClosedSkeleton12 v := by
  rw [cov911] at hv
  simp only [bucket911,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k911_0
  · exact hv.symm ▸ k911_1
  · exact hv.symm ▸ k911_2
  · exact hv.symm ▸ k911_3
  · exact hv.symm ▸ k911_4
  · exact hv.symm ▸ k911_5
  · exact hv.symm ▸ k911_6
  · exact hv.symm ▸ k911_7
  · exact hv.symm ▸ k911_8
  · exact hv.symm ▸ k911_9
  · exact hv.symm ▸ k911_10
  · exact hv.symm ▸ k911_11
  · exact hv.symm ▸ k911_12
  · exact hv.symm ▸ k911_13
  · exact hv.symm ▸ k911_14
#print axioms close911
end AK3.Cost13.Batch
