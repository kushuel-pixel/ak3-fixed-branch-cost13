import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix15 : List Int := [-1,-6,-6,-1,-1,-1]
private def w15_0 : List Int := [-6,1,-6,-6,-6,-1,-1,-6,-6,-1,-1,-1]
private theorem k15_0 : ClosedSkeleton12 w15_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w15_1 : List Int := [-6,1,6,6,6,-1,-1,-6,-6,-1,-1,-1]
private theorem k15_1 : ClosedSkeleton12 w15_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w15_2 : List Int := [-6,1,1,6,1,-6,-1,-6,-6,-1,-1,-1]
private theorem k15_2 : ClosedSkeleton12 w15_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w15_3 : List Int := [6,-1,-6,1,-6,-6,-1,-6,-6,-1,-1,-1]
private theorem k15_3 : ClosedSkeleton12 w15_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w15_4 : List Int := [6,-1,6,1,-6,-6,-1,-6,-6,-1,-1,-1]
private theorem k15_4 : ClosedSkeleton12 w15_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w15_5 : List Int := [-6,-6,-1,-1,-1,6,-1,-6,-6,-1,-1,-1]
private theorem k15_5 : ClosedSkeleton12 w15_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w15_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w15_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w15_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w15_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w15_5 28 (by decide +kernel))
private def w15_6 : List Int := [-6,-6,1,1,1,6,-1,-6,-6,-1,-1,-1]
private theorem k15_6 : ClosedSkeleton12 w15_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w15_7 : List Int := [6,1,1,-6,1,6,-1,-6,-6,-1,-1,-1]
private theorem k15_7 : ClosedSkeleton12 w15_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w15_8 : List Int := [6,1,1,6,1,6,-1,-6,-6,-1,-1,-1]
private theorem k15_8 : ClosedSkeleton12 w15_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w15_9 : List Int := [-6,-1,6,1,6,6,-1,-6,-6,-1,-1,-1]
private theorem k15_9 : ClosedSkeleton12 w15_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket15 : List (List Int) := [w15_0,w15_1,w15_2,w15_3,w15_4,w15_5,w15_6,w15_7,w15_8,w15_9]
private theorem cov15 : dfaShardWords suffix15 6 = bucket15 := by decide +kernel
theorem close15 (v : List Int) (hv : v ∈ dfaShardWords suffix15 6) : ClosedSkeleton12 v := by
  rw [cov15] at hv
  simp only [bucket15,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k15_0
  · exact hv.symm ▸ k15_1
  · exact hv.symm ▸ k15_2
  · exact hv.symm ▸ k15_3
  · exact hv.symm ▸ k15_4
  · exact hv.symm ▸ k15_5
  · exact hv.symm ▸ k15_6
  · exact hv.symm ▸ k15_7
  · exact hv.symm ▸ k15_8
  · exact hv.symm ▸ k15_9
#print axioms close15
end AK3.Cost13.Batch
