import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix816 : List Int := [-1,6,1,1,1,6]
private def w816_0 : List Int := [-6,-1,6,6,-1,-1,-1,6,1,1,1,6]
private theorem k816_0 : ClosedSkeleton12 w816_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w816_1 : List Int := [1,-6,-6,-1,-6,-1,-1,6,1,1,1,6]
private theorem k816_1 : ClosedSkeleton12 w816_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w816_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w816_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w816_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w816_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w816_1 28 (by decide +kernel))
private def w816_2 : List Int := [-6,-1,-6,-1,-1,-6,-1,6,1,1,1,6]
private theorem k816_2 : ClosedSkeleton12 w816_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w816_3 : List Int := [6,6,-1,-6,1,-6,-1,6,1,1,1,6]
private theorem k816_3 : ClosedSkeleton12 w816_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w816_4 : List Int := [1,1,6,1,-6,-6,-1,6,1,1,1,6]
private theorem k816_4 : ClosedSkeleton12 w816_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w816_5 : List Int := [-1,6,1,-6,-6,-6,-1,6,1,1,1,6]
private theorem k816_5 : ClosedSkeleton12 w816_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w816_6 : List Int := [-6,-1,-6,-1,-1,6,-1,6,1,1,1,6]
private theorem k816_6 : ClosedSkeleton12 w816_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w816_7 : List Int := [6,6,-1,-6,1,6,-1,6,1,1,1,6]
private theorem k816_7 : ClosedSkeleton12 w816_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w816_8 : List Int := [1,1,6,1,6,6,-1,6,1,1,1,6]
private theorem k816_8 : ClosedSkeleton12 w816_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w816_9 : List Int := [-1,6,1,6,6,6,-1,6,1,1,1,6]
private theorem k816_9 : ClosedSkeleton12 w816_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket816 : List (List Int) := [w816_0,w816_1,w816_2,w816_3,w816_4,w816_5,w816_6,w816_7,w816_8,w816_9]
private theorem cov816 : dfaShardWords suffix816 6 = bucket816 := by decide +kernel
theorem close816 (v : List Int) (hv : v ∈ dfaShardWords suffix816 6) : ClosedSkeleton12 v := by
  rw [cov816] at hv
  simp only [bucket816,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k816_0
  · exact hv.symm ▸ k816_1
  · exact hv.symm ▸ k816_2
  · exact hv.symm ▸ k816_3
  · exact hv.symm ▸ k816_4
  · exact hv.symm ▸ k816_5
  · exact hv.symm ▸ k816_6
  · exact hv.symm ▸ k816_7
  · exact hv.symm ▸ k816_8
  · exact hv.symm ▸ k816_9
#print axioms close816
end AK3.Cost13.Batch
