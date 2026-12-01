import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix709 : List Int := [1,6,-1,-6,-6,-6]
private def w709_0 : List Int := [-6,1,1,1,1,1,1,6,-1,-6,-6,-6]
private theorem k709_0 : ClosedSkeleton12 w709_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w709_1 : List Int := [1,1,-6,1,1,1,1,6,-1,-6,-6,-6]
private theorem k709_1 : ClosedSkeleton12 w709_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w709_2 : List Int := [1,-6,-6,-6,1,-6,1,6,-1,-6,-6,-6]
private theorem k709_2 : ClosedSkeleton12 w709_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w709_3 : List Int := [1,6,6,6,1,-6,1,6,-1,-6,-6,-6]
private theorem k709_3 : ClosedSkeleton12 w709_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w709_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w709_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w709_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w709_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w709_3 28 (by decide +kernel))
private def w709_4 : List Int := [-1,6,-1,-1,-1,6,1,6,-1,-6,-6,-6]
private theorem k709_4 : ClosedSkeleton12 w709_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w709_5 : List Int := [-1,6,1,1,1,6,1,6,-1,-6,-6,-6]
private theorem k709_5 : ClosedSkeleton12 w709_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w709_6 : List Int := [-6,-6,-6,-1,6,6,1,6,-1,-6,-6,-6]
private theorem k709_6 : ClosedSkeleton12 w709_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w709_7 : List Int := [6,6,6,-1,6,6,1,6,-1,-6,-6,-6]
private theorem k709_7 : ClosedSkeleton12 w709_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket709 : List (List Int) := [w709_0,w709_1,w709_2,w709_3,w709_4,w709_5,w709_6,w709_7]
private theorem cov709 : dfaShardWords suffix709 6 = bucket709 := by decide +kernel
theorem close709 (v : List Int) (hv : v ∈ dfaShardWords suffix709 6) : ClosedSkeleton12 v := by
  rw [cov709] at hv
  simp only [bucket709,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k709_0
  · exact hv.symm ▸ k709_1
  · exact hv.symm ▸ k709_2
  · exact hv.symm ▸ k709_3
  · exact hv.symm ▸ k709_4
  · exact hv.symm ▸ k709_5
  · exact hv.symm ▸ k709_6
  · exact hv.symm ▸ k709_7
#print axioms close709
end AK3.Cost13.Batch
