import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix834 : List Int := [-1,6,6,1,1,6]
private def w834_0 : List Int := [6,6,-1,-6,-6,-1,-1,6,6,1,1,6]
private theorem k834_0 : ClosedSkeleton12 w834_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w834_1 : List Int := [6,1,-6,-6,-1,-6,-1,6,6,1,1,6]
private theorem k834_1 : ClosedSkeleton12 w834_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w834_2 : List Int := [-1,6,-1,6,1,-6,-1,6,6,1,1,6]
private theorem k834_2 : ClosedSkeleton12 w834_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w834_3 : List Int := [1,6,6,-1,-6,-6,-1,6,6,1,1,6]
private theorem k834_3 : ClosedSkeleton12 w834_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w834_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w834_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w834_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w834_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w834_3 28 (by decide +kernel))
private def w834_4 : List Int := [1,6,6,1,-6,-6,-1,6,6,1,1,6]
private theorem k834_4 : ClosedSkeleton12 w834_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w834_5 : List Int := [-1,-1,-6,-1,-1,6,-1,6,6,1,1,6]
private theorem k834_5 : ClosedSkeleton12 w834_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w834_6 : List Int := [-1,-1,-6,1,1,6,-1,6,6,1,1,6]
private theorem k834_6 : ClosedSkeleton12 w834_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket834 : List (List Int) := [w834_0,w834_1,w834_2,w834_3,w834_4,w834_5,w834_6]
private theorem cov834 : dfaShardWords suffix834 6 = bucket834 := by decide +kernel
theorem close834 (v : List Int) (hv : v ∈ dfaShardWords suffix834 6) : ClosedSkeleton12 v := by
  rw [cov834] at hv
  simp only [bucket834,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k834_0
  · exact hv.symm ▸ k834_1
  · exact hv.symm ▸ k834_2
  · exact hv.symm ▸ k834_3
  · exact hv.symm ▸ k834_4
  · exact hv.symm ▸ k834_5
  · exact hv.symm ▸ k834_6
#print axioms close834
end AK3.Cost13.Batch
