import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix365 : List Int := [6,1,-6,1,-6,1]
private def w365_0 : List Int := [6,1,6,-1,-1,-1,6,1,-6,1,-6,1]
private theorem k365_0 : ClosedSkeleton12 w365_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w365_1 : List Int := [-1,6,-1,-6,-6,-1,6,1,-6,1,-6,1]
private theorem k365_1 : ClosedSkeleton12 w365_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w365_2 : List Int := [1,1,6,-1,6,-1,6,1,-6,1,-6,1]
private theorem k365_2 : ClosedSkeleton12 w365_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w365_3 : List Int := [1,6,1,1,1,1,6,1,-6,1,-6,1]
private theorem k365_3 : ClosedSkeleton12 w365_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w365_4 : List Int := [6,1,6,1,1,1,6,1,-6,1,-6,1]
private theorem k365_4 : ClosedSkeleton12 w365_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w365_5 : List Int := [-1,-1,-6,-1,-6,1,6,1,-6,1,-6,1]
private theorem k365_5 : ClosedSkeleton12 w365_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w365_6 : List Int := [-1,-1,-6,1,-6,1,6,1,-6,1,-6,1]
private theorem k365_6 : ClosedSkeleton12 w365_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w365_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w365_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w365_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w365_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w365_6 28 (by decide +kernel))
private def w365_7 : List Int := [-6,-6,-6,1,6,1,6,1,-6,1,-6,1]
private theorem k365_7 : ClosedSkeleton12 w365_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w365_8 : List Int := [6,6,6,1,6,1,6,1,-6,1,-6,1]
private theorem k365_8 : ClosedSkeleton12 w365_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w365_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w365_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w365_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w365_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w365_8 28 (by decide +kernel))
private def w365_9 : List Int := [1,-6,-1,6,6,1,6,1,-6,1,-6,1]
private theorem k365_9 : ClosedSkeleton12 w365_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w365_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w365_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w365_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w365_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w365_9 28 (by decide +kernel))
private def w365_10 : List Int := [1,-6,1,6,6,1,6,1,-6,1,-6,1]
private theorem k365_10 : ClosedSkeleton12 w365_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w365_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w365_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w365_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w365_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w365_10 28 (by decide +kernel))
private def w365_11 : List Int := [6,1,1,-6,-1,6,6,1,-6,1,-6,1]
private theorem k365_11 : ClosedSkeleton12 w365_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w365_12 : List Int := [6,1,1,6,-1,6,6,1,-6,1,-6,1]
private theorem k365_12 : ClosedSkeleton12 w365_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w365_13 : List Int := [6,6,6,6,1,6,6,1,-6,1,-6,1]
private theorem k365_13 : ClosedSkeleton12 w365_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w365_14 : List Int := [-6,1,-6,1,6,6,6,1,-6,1,-6,1]
private theorem k365_14 : ClosedSkeleton12 w365_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket365 : List (List Int) := [w365_0,w365_1,w365_2,w365_3,w365_4,w365_5,w365_6,w365_7,w365_8,w365_9,w365_10,w365_11,w365_12,w365_13,w365_14]
private theorem cov365 : dfaShardWords suffix365 6 = bucket365 := by decide +kernel
theorem close365 (v : List Int) (hv : v ∈ dfaShardWords suffix365 6) : ClosedSkeleton12 v := by
  rw [cov365] at hv
  simp only [bucket365,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k365_0
  · exact hv.symm ▸ k365_1
  · exact hv.symm ▸ k365_2
  · exact hv.symm ▸ k365_3
  · exact hv.symm ▸ k365_4
  · exact hv.symm ▸ k365_5
  · exact hv.symm ▸ k365_6
  · exact hv.symm ▸ k365_7
  · exact hv.symm ▸ k365_8
  · exact hv.symm ▸ k365_9
  · exact hv.symm ▸ k365_10
  · exact hv.symm ▸ k365_11
  · exact hv.symm ▸ k365_12
  · exact hv.symm ▸ k365_13
  · exact hv.symm ▸ k365_14
#print axioms close365
end AK3.Cost13.Batch
