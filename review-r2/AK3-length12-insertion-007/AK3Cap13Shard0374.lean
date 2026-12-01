import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix374 : List Int := [6,1,6,1,-6,1]
private def w374_0 : List Int := [6,6,-1,-6,-1,-1,6,1,6,1,-6,1]
private theorem k374_0 : ClosedSkeleton12 w374_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w374_1 : List Int := [-1,-1,6,-1,-6,-1,6,1,6,1,-6,1]
private theorem k374_1 : ClosedSkeleton12 w374_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w374_2 : List Int := [1,6,-1,6,6,-1,6,1,6,1,-6,1]
private theorem k374_2 : ClosedSkeleton12 w374_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w374_3 : List Int := [-1,6,1,1,1,1,6,1,6,1,-6,1]
private theorem k374_3 : ClosedSkeleton12 w374_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w374_4 : List Int := [-6,-6,-6,-1,6,1,6,1,6,1,-6,1]
private theorem k374_4 : ClosedSkeleton12 w374_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w374_5 : List Int := [6,6,6,-1,6,1,6,1,6,1,-6,1]
private theorem k374_5 : ClosedSkeleton12 w374_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w374_6 : List Int := [-1,-6,-6,-1,-1,6,6,1,6,1,-6,1]
private theorem k374_6 : ClosedSkeleton12 w374_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w374_7 : List Int := [-6,1,1,-6,1,6,6,1,6,1,-6,1]
private theorem k374_7 : ClosedSkeleton12 w374_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w374_8 : List Int := [1,1,-6,-6,1,6,6,1,6,1,-6,1]
private theorem k374_8 : ClosedSkeleton12 w374_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w374_9 : List Int := [-1,6,-1,-1,6,6,6,1,6,1,-6,1]
private theorem k374_9 : ClosedSkeleton12 w374_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w374_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w374_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w374_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w374_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w374_9 28 (by decide +kernel))
private def w374_10 : List Int := [-6,-1,-6,1,6,6,6,1,6,1,-6,1]
private theorem k374_10 : ClosedSkeleton12 w374_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket374 : List (List Int) := [w374_0,w374_1,w374_2,w374_3,w374_4,w374_5,w374_6,w374_7,w374_8,w374_9,w374_10]
private theorem cov374 : dfaShardWords suffix374 6 = bucket374 := by decide +kernel
theorem close374 (v : List Int) (hv : v ∈ dfaShardWords suffix374 6) : ClosedSkeleton12 v := by
  rw [cov374] at hv
  simp only [bucket374,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k374_0
  · exact hv.symm ▸ k374_1
  · exact hv.symm ▸ k374_2
  · exact hv.symm ▸ k374_3
  · exact hv.symm ▸ k374_4
  · exact hv.symm ▸ k374_5
  · exact hv.symm ▸ k374_6
  · exact hv.symm ▸ k374_7
  · exact hv.symm ▸ k374_8
  · exact hv.symm ▸ k374_9
  · exact hv.symm ▸ k374_10
#print axioms close374
end AK3.Cost13.Batch
