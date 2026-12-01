import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix191 : List Int := [6,1,1,1,6,-1]
private def w191_0 : List Int := [6,1,1,-6,-1,-1,6,1,1,1,6,-1]
private theorem k191_0 : ClosedSkeleton12 w191_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w191_1 : List Int := [6,1,1,6,-1,-1,6,1,1,1,6,-1]
private theorem k191_1 : ClosedSkeleton12 w191_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w191_2 : List Int := [1,6,-1,-1,-6,-1,6,1,1,1,6,-1]
private theorem k191_2 : ClosedSkeleton12 w191_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w191_3 : List Int := [-6,1,-6,1,6,-1,6,1,1,1,6,-1]
private theorem k191_3 : ClosedSkeleton12 w191_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w191_4 : List Int := [-6,-6,-1,-6,-6,1,6,1,1,1,6,-1]
private theorem k191_4 : ClosedSkeleton12 w191_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w191_5 : List Int := [-6,-6,-1,6,6,1,6,1,1,1,6,-1]
private theorem k191_5 : ClosedSkeleton12 w191_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w191_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w191_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w191_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w191_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w191_5 28 (by decide +kernel))
private def w191_6 : List Int := [1,-6,-1,6,-1,6,6,1,1,1,6,-1]
private theorem k191_6 : ClosedSkeleton12 w191_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w191_7 : List Int := [1,-6,1,6,-1,6,6,1,1,1,6,-1]
private theorem k191_7 : ClosedSkeleton12 w191_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w191_8 : List Int := [-6,-1,-6,-6,1,6,6,1,1,1,6,-1]
private theorem k191_8 : ClosedSkeleton12 w191_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w191_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w191_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w191_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w191_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w191_8 28 (by decide +kernel))
private def w191_9 : List Int := [-1,6,6,1,6,6,6,1,1,1,6,-1]
private theorem k191_9 : ClosedSkeleton12 w191_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket191 : List (List Int) := [w191_0,w191_1,w191_2,w191_3,w191_4,w191_5,w191_6,w191_7,w191_8,w191_9]
private theorem cov191 : dfaShardWords suffix191 6 = bucket191 := by decide +kernel
theorem close191 (v : List Int) (hv : v ∈ dfaShardWords suffix191 6) : ClosedSkeleton12 v := by
  rw [cov191] at hv
  simp only [bucket191,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k191_0
  · exact hv.symm ▸ k191_1
  · exact hv.symm ▸ k191_2
  · exact hv.symm ▸ k191_3
  · exact hv.symm ▸ k191_4
  · exact hv.symm ▸ k191_5
  · exact hv.symm ▸ k191_6
  · exact hv.symm ▸ k191_7
  · exact hv.symm ▸ k191_8
  · exact hv.symm ▸ k191_9
#print axioms close191
end AK3.Cost13.Batch
