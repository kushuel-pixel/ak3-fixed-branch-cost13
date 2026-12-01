import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix260 : List Int := [-6,-6,-6,1,1,1]
private def w260_0 : List Int := [1,-6,-1,6,-1,-1,-6,-6,-6,1,1,1]
private theorem k260_0 : ClosedSkeleton12 w260_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w260_1 : List Int := [1,-6,1,6,-1,-1,-6,-6,-6,1,1,1]
private theorem k260_1 : ClosedSkeleton12 w260_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w260_2 : List Int := [-1,6,6,1,6,-1,-6,-6,-6,1,1,1]
private theorem k260_2 : ClosedSkeleton12 w260_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w260_3 : List Int := [-1,-6,1,6,1,1,-6,-6,-6,1,1,1]
private theorem k260_3 : ClosedSkeleton12 w260_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w260_4 : List Int := [-1,-1,-6,-6,-6,1,-6,-6,-6,1,1,1]
private theorem k260_4 : ClosedSkeleton12 w260_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w260_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w260_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w260_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w260_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w260_4 28 (by decide +kernel))
private def w260_5 : List Int := [1,6,6,-1,6,1,-6,-6,-6,1,1,1]
private theorem k260_5 : ClosedSkeleton12 w260_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w260_6 : List Int := [1,6,6,1,6,1,-6,-6,-6,1,1,1]
private theorem k260_6 : ClosedSkeleton12 w260_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w260_7 : List Int := [-1,-1,6,6,6,1,-6,-6,-6,1,1,1]
private theorem k260_7 : ClosedSkeleton12 w260_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w260_8 : List Int := [-1,6,-1,-1,-1,-6,-6,-6,-6,1,1,1]
private theorem k260_8 : ClosedSkeleton12 w260_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w260_9 : List Int := [-1,6,1,1,1,-6,-6,-6,-6,1,1,1]
private theorem k260_9 : ClosedSkeleton12 w260_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket260 : List (List Int) := [w260_0,w260_1,w260_2,w260_3,w260_4,w260_5,w260_6,w260_7,w260_8,w260_9]
private theorem cov260 : dfaShardWords suffix260 6 = bucket260 := by decide +kernel
theorem close260 (v : List Int) (hv : v ∈ dfaShardWords suffix260 6) : ClosedSkeleton12 v := by
  rw [cov260] at hv
  simp only [bucket260,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k260_0
  · exact hv.symm ▸ k260_1
  · exact hv.symm ▸ k260_2
  · exact hv.symm ▸ k260_3
  · exact hv.symm ▸ k260_4
  · exact hv.symm ▸ k260_5
  · exact hv.symm ▸ k260_6
  · exact hv.symm ▸ k260_7
  · exact hv.symm ▸ k260_8
  · exact hv.symm ▸ k260_9
#print axioms close260
end AK3.Cost13.Batch
