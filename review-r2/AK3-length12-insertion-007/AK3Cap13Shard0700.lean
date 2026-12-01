import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix700 : List Int := [1,6,6,1,-6,-6]
private def w700_0 : List Int := [-6,1,6,1,1,1,1,6,6,1,-6,-6]
private theorem k700_0 : ClosedSkeleton12 w700_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w700_1 : List Int := [6,6,1,6,1,1,1,6,6,1,-6,-6]
private theorem k700_1 : ClosedSkeleton12 w700_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w700_2 : List Int := [-1,-6,-1,-6,-6,1,1,6,6,1,-6,-6]
private theorem k700_2 : ClosedSkeleton12 w700_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w700_3 : List Int := [1,1,-6,-1,6,1,1,6,6,1,-6,-6]
private theorem k700_3 : ClosedSkeleton12 w700_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w700_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w700_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w700_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w700_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w700_3 28 (by decide +kernel))
private def w700_4 : List Int := [6,-1,-1,-6,-1,-6,1,6,6,1,-6,-6]
private theorem k700_4 : ClosedSkeleton12 w700_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w700_5 : List Int := [-1,-6,1,1,-6,-6,1,6,6,1,-6,-6]
private theorem k700_5 : ClosedSkeleton12 w700_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w700_6 : List Int := [1,1,6,6,-1,6,1,6,6,1,-6,-6]
private theorem k700_6 : ClosedSkeleton12 w700_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w700_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w700_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w700_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w700_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w700_6 28 (by decide +kernel))
private def w700_7 : List Int := [-1,6,6,1,1,6,1,6,6,1,-6,-6]
private theorem k700_7 : ClosedSkeleton12 w700_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w700_8 : List Int := [-6,-6,-6,-6,1,6,1,6,6,1,-6,-6]
private theorem k700_8 : ClosedSkeleton12 w700_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w700_9 : List Int := [6,1,-6,-1,6,6,1,6,6,1,-6,-6]
private theorem k700_9 : ClosedSkeleton12 w700_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket700 : List (List Int) := [w700_0,w700_1,w700_2,w700_3,w700_4,w700_5,w700_6,w700_7,w700_8,w700_9]
private theorem cov700 : dfaShardWords suffix700 6 = bucket700 := by decide +kernel
theorem close700 (v : List Int) (hv : v ∈ dfaShardWords suffix700 6) : ClosedSkeleton12 v := by
  rw [cov700] at hv
  simp only [bucket700,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k700_0
  · exact hv.symm ▸ k700_1
  · exact hv.symm ▸ k700_2
  · exact hv.symm ▸ k700_3
  · exact hv.symm ▸ k700_4
  · exact hv.symm ▸ k700_5
  · exact hv.symm ▸ k700_6
  · exact hv.symm ▸ k700_7
  · exact hv.symm ▸ k700_8
  · exact hv.symm ▸ k700_9
#print axioms close700
end AK3.Cost13.Batch
