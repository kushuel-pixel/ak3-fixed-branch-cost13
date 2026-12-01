import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix633 : List Int := [-1,-6,1,6,1,-6]
private def w633_0 : List Int := [6,-1,-6,-1,-1,-1,-1,-6,1,6,1,-6]
private theorem k633_0 : ClosedSkeleton12 w633_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w633_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w633_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w633_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w633_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w633_0 28 (by decide +kernel))
private def w633_1 : List Int := [6,-1,6,-1,-1,-1,-1,-6,1,6,1,-6]
private theorem k633_1 : ClosedSkeleton12 w633_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w633_2 : List Int := [-6,-1,-1,-1,-6,-1,-1,-6,1,6,1,-6]
private theorem k633_2 : ClosedSkeleton12 w633_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w633_3 : List Int := [-6,1,1,1,-6,-1,-1,-6,1,6,1,-6]
private theorem k633_3 : ClosedSkeleton12 w633_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w633_4 : List Int := [1,1,-6,1,-6,-1,-1,-6,1,6,1,-6]
private theorem k633_4 : ClosedSkeleton12 w633_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w633_5 : List Int := [-1,-6,1,6,6,-1,-1,-6,1,6,1,-6]
private theorem k633_5 : ClosedSkeleton12 w633_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w633_6 : List Int := [6,6,6,6,-1,-6,-1,-6,1,6,1,-6]
private theorem k633_6 : ClosedSkeleton12 w633_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w633_7 : List Int := [-6,-6,-1,-6,-6,-6,-1,-6,1,6,1,-6]
private theorem k633_7 : ClosedSkeleton12 w633_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w633_8 : List Int := [6,6,6,6,-1,6,-1,-6,1,6,1,-6]
private theorem k633_8 : ClosedSkeleton12 w633_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w633_9 : List Int := [-6,-6,-1,6,6,6,-1,-6,1,6,1,-6]
private theorem k633_9 : ClosedSkeleton12 w633_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket633 : List (List Int) := [w633_0,w633_1,w633_2,w633_3,w633_4,w633_5,w633_6,w633_7,w633_8,w633_9]
private theorem cov633 : dfaShardWords suffix633 6 = bucket633 := by decide +kernel
theorem close633 (v : List Int) (hv : v ∈ dfaShardWords suffix633 6) : ClosedSkeleton12 v := by
  rw [cov633] at hv
  simp only [bucket633,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k633_0
  · exact hv.symm ▸ k633_1
  · exact hv.symm ▸ k633_2
  · exact hv.symm ▸ k633_3
  · exact hv.symm ▸ k633_4
  · exact hv.symm ▸ k633_5
  · exact hv.symm ▸ k633_6
  · exact hv.symm ▸ k633_7
  · exact hv.symm ▸ k633_8
  · exact hv.symm ▸ k633_9
#print axioms close633
end AK3.Cost13.Batch
