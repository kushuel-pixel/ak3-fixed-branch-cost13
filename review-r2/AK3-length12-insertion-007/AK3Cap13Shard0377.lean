import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix377 : List Int := [6,6,6,1,-6,1]
private def w377_0 : List Int := [6,-1,-1,6,-1,-1,6,6,6,1,-6,1]
private theorem k377_0 : ClosedSkeleton12 w377_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w377_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w377_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w377_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w377_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w377_0 28 (by decide +kernel))
private def w377_1 : List Int := [1,-6,-1,-1,-6,-1,6,6,6,1,-6,1]
private theorem k377_1 : ClosedSkeleton12 w377_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w377_2 : List Int := [1,-6,1,1,-6,-1,6,6,6,1,-6,1]
private theorem k377_2 : ClosedSkeleton12 w377_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w377_3 : List Int := [-6,-1,6,-1,6,-1,6,6,6,1,-6,1]
private theorem k377_3 : ClosedSkeleton12 w377_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w377_4 : List Int := [1,6,6,6,6,-1,6,6,6,1,-6,1]
private theorem k377_4 : ClosedSkeleton12 w377_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w377_5 : List Int := [-1,-1,-6,-6,1,1,6,6,6,1,-6,1]
private theorem k377_5 : ClosedSkeleton12 w377_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w377_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w377_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w377_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w377_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w377_5 28 (by decide +kernel))
private def w377_6 : List Int := [-6,1,-6,1,-6,1,6,6,6,1,-6,1]
private theorem k377_6 : ClosedSkeleton12 w377_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w377_7 : List Int := [-6,-6,1,-6,-6,1,6,6,6,1,-6,1]
private theorem k377_7 : ClosedSkeleton12 w377_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w377_8 : List Int := [6,-1,-6,-1,6,1,6,6,6,1,-6,1]
private theorem k377_8 : ClosedSkeleton12 w377_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w377_9 : List Int := [6,-1,6,-1,6,1,6,6,6,1,-6,1]
private theorem k377_9 : ClosedSkeleton12 w377_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w377_10 : List Int := [-6,-1,6,6,-1,6,6,6,6,1,-6,1]
private theorem k377_10 : ClosedSkeleton12 w377_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w377_11 : List Int := [1,1,6,1,1,6,6,6,6,1,-6,1]
private theorem k377_11 : ClosedSkeleton12 w377_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w377_12 : List Int := [-1,6,1,-6,1,6,6,6,6,1,-6,1]
private theorem k377_12 : ClosedSkeleton12 w377_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w377_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w377_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w377_12 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w377_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w377_12 28 (by decide +kernel))
private def w377_13 : List Int := [-1,6,1,6,1,6,6,6,6,1,-6,1]
private theorem k377_13 : ClosedSkeleton12 w377_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket377 : List (List Int) := [w377_0,w377_1,w377_2,w377_3,w377_4,w377_5,w377_6,w377_7,w377_8,w377_9,w377_10,w377_11,w377_12,w377_13]
private theorem cov377 : dfaShardWords suffix377 6 = bucket377 := by decide +kernel
theorem close377 (v : List Int) (hv : v ∈ dfaShardWords suffix377 6) : ClosedSkeleton12 v := by
  rw [cov377] at hv
  simp only [bucket377,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k377_0
  · exact hv.symm ▸ k377_1
  · exact hv.symm ▸ k377_2
  · exact hv.symm ▸ k377_3
  · exact hv.symm ▸ k377_4
  · exact hv.symm ▸ k377_5
  · exact hv.symm ▸ k377_6
  · exact hv.symm ▸ k377_7
  · exact hv.symm ▸ k377_8
  · exact hv.symm ▸ k377_9
  · exact hv.symm ▸ k377_10
  · exact hv.symm ▸ k377_11
  · exact hv.symm ▸ k377_12
  · exact hv.symm ▸ k377_13
#print axioms close377
end AK3.Cost13.Batch
