import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix767 : List Int := [6,1,1,-6,-1,6]
private def w767_0 : List Int := [1,6,6,-1,-1,-1,6,1,1,-6,-1,6]
private theorem k767_0 : ClosedSkeleton12 w767_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w767_1 : List Int := [-1,-1,6,6,-1,-1,6,1,1,-6,-1,6]
private theorem k767_1 : ClosedSkeleton12 w767_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w767_2 : List Int := [-6,-1,6,-1,-6,-1,6,1,1,-6,-1,6]
private theorem k767_2 : ClosedSkeleton12 w767_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w767_3 : List Int := [1,-6,-6,-6,-6,-1,6,1,1,-6,-1,6]
private theorem k767_3 : ClosedSkeleton12 w767_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w767_4 : List Int := [6,1,6,-1,6,-1,6,1,1,-6,-1,6]
private theorem k767_4 : ClosedSkeleton12 w767_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w767_5 : List Int := [1,6,6,1,1,1,6,1,1,-6,-1,6]
private theorem k767_5 : ClosedSkeleton12 w767_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w767_6 : List Int := [-1,-1,6,6,1,1,6,1,1,-6,-1,6]
private theorem k767_6 : ClosedSkeleton12 w767_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w767_7 : List Int := [-6,-1,6,-1,-6,1,6,1,1,-6,-1,6]
private theorem k767_7 : ClosedSkeleton12 w767_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w767_8 : List Int := [1,-6,-6,-6,-6,1,6,1,1,-6,-1,6]
private theorem k767_8 : ClosedSkeleton12 w767_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w767_9 : List Int := [6,1,6,-1,6,1,6,1,1,-6,-1,6]
private theorem k767_9 : ClosedSkeleton12 w767_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w767_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w767_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w767_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w767_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w767_9 28 (by decide +kernel))
private def w767_10 : List Int := [6,1,-6,-6,-1,6,6,1,1,-6,-1,6]
private theorem k767_10 : ClosedSkeleton12 w767_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w767_11 : List Int := [-1,6,-1,6,1,6,6,1,1,-6,-1,6]
private theorem k767_11 : ClosedSkeleton12 w767_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w767_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w767_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w767_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w767_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w767_11 28 (by decide +kernel))
private def w767_12 : List Int := [1,1,1,1,6,6,6,1,1,-6,-1,6]
private theorem k767_12 : ClosedSkeleton12 w767_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket767 : List (List Int) := [w767_0,w767_1,w767_2,w767_3,w767_4,w767_5,w767_6,w767_7,w767_8,w767_9,w767_10,w767_11,w767_12]
private theorem cov767 : dfaShardWords suffix767 6 = bucket767 := by decide +kernel
theorem close767 (v : List Int) (hv : v ∈ dfaShardWords suffix767 6) : ClosedSkeleton12 v := by
  rw [cov767] at hv
  simp only [bucket767,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k767_0
  · exact hv.symm ▸ k767_1
  · exact hv.symm ▸ k767_2
  · exact hv.symm ▸ k767_3
  · exact hv.symm ▸ k767_4
  · exact hv.symm ▸ k767_5
  · exact hv.symm ▸ k767_6
  · exact hv.symm ▸ k767_7
  · exact hv.symm ▸ k767_8
  · exact hv.symm ▸ k767_9
  · exact hv.symm ▸ k767_10
  · exact hv.symm ▸ k767_11
  · exact hv.symm ▸ k767_12
#print axioms close767
end AK3.Cost13.Batch
