import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix812 : List Int := [6,1,1,1,1,6]
private def w812_0 : List Int := [-6,1,-6,-1,-1,-1,6,1,1,1,1,6]
private theorem k812_0 : ClosedSkeleton12 w812_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w812_1 : List Int := [1,6,1,-6,-6,-1,6,1,1,1,1,6]
private theorem k812_1 : ClosedSkeleton12 w812_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w812_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w812_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w812_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w812_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w812_1 28 (by decide +kernel))
private def w812_2 : List Int := [-1,-1,6,1,6,-1,6,1,1,1,1,6]
private theorem k812_2 : ClosedSkeleton12 w812_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w812_3 : List Int := [-6,1,-6,1,1,1,6,1,1,1,1,6]
private theorem k812_3 : ClosedSkeleton12 w812_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w812_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w812_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w812_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w812_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w812_3 28 (by decide +kernel))
private def w812_4 : List Int := [-6,-6,1,-6,1,1,6,1,1,1,1,6]
private theorem k812_4 : ClosedSkeleton12 w812_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w812_5 : List Int := [1,1,6,-1,-6,1,6,1,1,1,1,6]
private theorem k812_5 : ClosedSkeleton12 w812_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w812_6 : List Int := [1,6,-1,-6,-6,1,6,1,1,1,1,6]
private theorem k812_6 : ClosedSkeleton12 w812_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w812_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w812_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w812_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w812_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w812_6 28 (by decide +kernel))
private def w812_7 : List Int := [-1,-1,6,-1,6,1,6,1,1,1,1,6]
private theorem k812_7 : ClosedSkeleton12 w812_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w812_8 : List Int := [-1,6,-1,6,6,1,6,1,1,1,1,6]
private theorem k812_8 : ClosedSkeleton12 w812_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w812_9 : List Int := [-6,-1,-1,6,-1,6,6,1,1,1,1,6]
private theorem k812_9 : ClosedSkeleton12 w812_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w812_10 : List Int := [-6,-1,-1,6,1,6,6,1,1,1,1,6]
private theorem k812_10 : ClosedSkeleton12 w812_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w812_11 : List Int := [-1,-6,1,1,6,6,6,1,1,1,1,6]
private theorem k812_11 : ClosedSkeleton12 w812_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket812 : List (List Int) := [w812_0,w812_1,w812_2,w812_3,w812_4,w812_5,w812_6,w812_7,w812_8,w812_9,w812_10,w812_11]
private theorem cov812 : dfaShardWords suffix812 6 = bucket812 := by decide +kernel
theorem close812 (v : List Int) (hv : v ∈ dfaShardWords suffix812 6) : ClosedSkeleton12 v := by
  rw [cov812] at hv
  simp only [bucket812,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k812_0
  · exact hv.symm ▸ k812_1
  · exact hv.symm ▸ k812_2
  · exact hv.symm ▸ k812_3
  · exact hv.symm ▸ k812_4
  · exact hv.symm ▸ k812_5
  · exact hv.symm ▸ k812_6
  · exact hv.symm ▸ k812_7
  · exact hv.symm ▸ k812_8
  · exact hv.symm ▸ k812_9
  · exact hv.symm ▸ k812_10
  · exact hv.symm ▸ k812_11
#print axioms close812
end AK3.Cost13.Batch
