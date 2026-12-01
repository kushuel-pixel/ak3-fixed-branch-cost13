import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix875 : List Int := [6,1,1,6,1,6]
private def w875_0 : List Int := [-1,-1,-6,-6,-1,-1,6,1,1,6,1,6]
private theorem k875_0 : ClosedSkeleton12 w875_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w875_1 : List Int := [-6,1,-6,-1,-6,-1,6,1,1,6,1,6]
private theorem k875_1 : ClosedSkeleton12 w875_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w875_2 : List Int := [6,1,-6,1,-6,-1,6,1,1,6,1,6]
private theorem k875_2 : ClosedSkeleton12 w875_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w875_3 : List Int := [-6,-1,-6,-1,6,-1,6,1,1,6,1,6]
private theorem k875_3 : ClosedSkeleton12 w875_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w875_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w875_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w875_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w875_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w875_3 28 (by decide +kernel))
private def w875_4 : List Int := [-1,6,1,1,6,-1,6,1,1,6,1,6]
private theorem k875_4 : ClosedSkeleton12 w875_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w875_5 : List Int := [1,-6,-1,-1,-6,1,6,1,1,6,1,6]
private theorem k875_5 : ClosedSkeleton12 w875_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w875_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w875_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w875_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w875_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w875_5 28 (by decide +kernel))
private def w875_6 : List Int := [1,-6,1,1,-6,1,6,1,1,6,1,6]
private theorem k875_6 : ClosedSkeleton12 w875_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w875_7 : List Int := [-6,-1,6,-1,6,1,6,1,1,6,1,6]
private theorem k875_7 : ClosedSkeleton12 w875_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w875_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w875_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w875_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w875_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w875_7 28 (by decide +kernel))
private def w875_8 : List Int := [1,6,6,6,6,1,6,1,1,6,1,6]
private theorem k875_8 : ClosedSkeleton12 w875_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w875_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w875_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w875_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w875_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w875_8 28 (by decide +kernel))
private def w875_9 : List Int := [6,-1,-6,-6,-1,6,6,1,1,6,1,6]
private theorem k875_9 : ClosedSkeleton12 w875_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w875_10 : List Int := [6,-1,6,6,-1,6,6,1,1,6,1,6]
private theorem k875_10 : ClosedSkeleton12 w875_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w875_11 : List Int := [6,1,1,1,1,6,6,1,1,6,1,6]
private theorem k875_11 : ClosedSkeleton12 w875_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w875_12 : List Int := [-1,-6,1,-6,1,6,6,1,1,6,1,6]
private theorem k875_12 : ClosedSkeleton12 w875_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket875 : List (List Int) := [w875_0,w875_1,w875_2,w875_3,w875_4,w875_5,w875_6,w875_7,w875_8,w875_9,w875_10,w875_11,w875_12]
private theorem cov875 : dfaShardWords suffix875 6 = bucket875 := by decide +kernel
theorem close875 (v : List Int) (hv : v ∈ dfaShardWords suffix875 6) : ClosedSkeleton12 v := by
  rw [cov875] at hv
  simp only [bucket875,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k875_0
  · exact hv.symm ▸ k875_1
  · exact hv.symm ▸ k875_2
  · exact hv.symm ▸ k875_3
  · exact hv.symm ▸ k875_4
  · exact hv.symm ▸ k875_5
  · exact hv.symm ▸ k875_6
  · exact hv.symm ▸ k875_7
  · exact hv.symm ▸ k875_8
  · exact hv.symm ▸ k875_9
  · exact hv.symm ▸ k875_10
  · exact hv.symm ▸ k875_11
  · exact hv.symm ▸ k875_12
#print axioms close875
end AK3.Cost13.Batch
