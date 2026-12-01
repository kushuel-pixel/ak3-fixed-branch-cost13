import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix751 : List Int := [-6,1,6,-1,-1,6]
private def w751_0 : List Int := [-1,6,1,-6,-1,-1,-6,1,6,-1,-1,6]
private theorem k751_0 : ClosedSkeleton12 w751_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w751_1 : List Int := [-1,6,1,6,-1,-1,-6,1,6,-1,-1,6]
private theorem k751_1 : ClosedSkeleton12 w751_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w751_2 : List Int := [6,6,1,1,-6,-1,-6,1,6,-1,-1,6]
private theorem k751_2 : ClosedSkeleton12 w751_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w751_3 : List Int := [-1,-1,-1,-1,6,-1,-6,1,6,-1,-1,6]
private theorem k751_3 : ClosedSkeleton12 w751_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w751_4 : List Int := [-6,1,1,6,6,-1,-6,1,6,-1,-1,6]
private theorem k751_4 : ClosedSkeleton12 w751_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w751_5 : List Int := [-6,-1,6,6,1,1,-6,1,6,-1,-1,6]
private theorem k751_5 : ClosedSkeleton12 w751_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w751_6 : List Int := [-1,-6,-6,1,-6,1,-6,1,6,-1,-1,6]
private theorem k751_6 : ClosedSkeleton12 w751_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w751_7 : List Int := [-1,-6,-6,1,6,1,-6,1,6,-1,-1,6]
private theorem k751_7 : ClosedSkeleton12 w751_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w751_8 : List Int := [6,1,6,-1,-1,-6,-6,1,6,-1,-1,6]
private theorem k751_8 : ClosedSkeleton12 w751_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w751_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w751_8 10 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w751_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w751_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w751_8 28 (by decide +kernel))
private def w751_9 : List Int := [-6,-6,1,6,1,-6,-6,1,6,-1,-1,6]
private theorem k751_9 : ClosedSkeleton12 w751_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w751_10 : List Int := [-1,6,-1,-6,-6,-6,-6,1,6,-1,-1,6]
private theorem k751_10 : ClosedSkeleton12 w751_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket751 : List (List Int) := [w751_0,w751_1,w751_2,w751_3,w751_4,w751_5,w751_6,w751_7,w751_8,w751_9,w751_10]
private theorem cov751 : dfaShardWords suffix751 6 = bucket751 := by decide +kernel
theorem close751 (v : List Int) (hv : v ∈ dfaShardWords suffix751 6) : ClosedSkeleton12 v := by
  rw [cov751] at hv
  simp only [bucket751,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k751_0
  · exact hv.symm ▸ k751_1
  · exact hv.symm ▸ k751_2
  · exact hv.symm ▸ k751_3
  · exact hv.symm ▸ k751_4
  · exact hv.symm ▸ k751_5
  · exact hv.symm ▸ k751_6
  · exact hv.symm ▸ k751_7
  · exact hv.symm ▸ k751_8
  · exact hv.symm ▸ k751_9
  · exact hv.symm ▸ k751_10
#print axioms close751
end AK3.Cost13.Batch
