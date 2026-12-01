import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix574 : List Int := [1,6,1,1,1,-6]
private def w574_0 : List Int := [-6,-1,-6,-6,1,1,1,6,1,1,1,-6]
private theorem k574_0 : ClosedSkeleton12 w574_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w574_1 : List Int := [-1,6,6,1,6,1,1,6,1,1,1,-6]
private theorem k574_1 : ClosedSkeleton12 w574_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w574_2 : List Int := [1,6,-1,-1,-1,-6,1,6,1,1,1,-6]
private theorem k574_2 : ClosedSkeleton12 w574_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w574_3 : List Int := [-6,-6,1,6,-1,-6,1,6,1,1,1,-6]
private theorem k574_3 : ClosedSkeleton12 w574_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w574_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w574_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w574_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w574_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w574_3 28 (by decide +kernel))
private def w574_4 : List Int := [1,6,1,1,1,-6,1,6,1,1,1,-6]
private theorem k574_4 : ClosedSkeleton12 w574_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w574_5 : List Int := [6,1,6,1,1,-6,1,6,1,1,1,-6]
private theorem k574_5 : ClosedSkeleton12 w574_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w574_6 : List Int := [-1,-1,-6,-1,-6,-6,1,6,1,1,1,-6]
private theorem k574_6 : ClosedSkeleton12 w574_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w574_7 : List Int := [-1,-1,-6,1,-6,-6,1,6,1,1,1,-6]
private theorem k574_7 : ClosedSkeleton12 w574_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w574_8 : List Int := [1,-6,-1,-1,-1,6,1,6,1,1,1,-6]
private theorem k574_8 : ClosedSkeleton12 w574_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w574_9 : List Int := [1,-6,1,1,1,6,1,6,1,1,1,-6]
private theorem k574_9 : ClosedSkeleton12 w574_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket574 : List (List Int) := [w574_0,w574_1,w574_2,w574_3,w574_4,w574_5,w574_6,w574_7,w574_8,w574_9]
private theorem cov574 : dfaShardWords suffix574 6 = bucket574 := by decide +kernel
theorem close574 (v : List Int) (hv : v ∈ dfaShardWords suffix574 6) : ClosedSkeleton12 v := by
  rw [cov574] at hv
  simp only [bucket574,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k574_0
  · exact hv.symm ▸ k574_1
  · exact hv.symm ▸ k574_2
  · exact hv.symm ▸ k574_3
  · exact hv.symm ▸ k574_4
  · exact hv.symm ▸ k574_5
  · exact hv.symm ▸ k574_6
  · exact hv.symm ▸ k574_7
  · exact hv.symm ▸ k574_8
  · exact hv.symm ▸ k574_9
#print axioms close574
end AK3.Cost13.Batch
