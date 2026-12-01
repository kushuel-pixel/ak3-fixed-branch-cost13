import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix608 : List Int := [-6,-6,1,-6,1,-6]
private def w608_0 : List Int := [6,-1,-1,-1,-1,-1,-6,-6,1,-6,1,-6]
private theorem k608_0 : ClosedSkeleton12 w608_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w608_1 : List Int := [-1,-6,1,-6,-1,-1,-6,-6,1,-6,1,-6]
private theorem k608_1 : ClosedSkeleton12 w608_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w608_2 : List Int := [-6,-6,1,1,-6,-1,-6,-6,1,-6,1,-6]
private theorem k608_2 : ClosedSkeleton12 w608_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w608_3 : List Int := [6,1,1,-6,-6,-1,-6,-6,1,-6,1,-6]
private theorem k608_3 : ClosedSkeleton12 w608_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w608_4 : List Int := [-6,-6,1,1,6,-1,-6,-6,1,-6,1,-6]
private theorem k608_4 : ClosedSkeleton12 w608_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w608_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w608_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w608_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w608_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w608_4 28 (by decide +kernel))
private def w608_5 : List Int := [6,1,1,6,6,-1,-6,-6,1,-6,1,-6]
private theorem k608_5 : ClosedSkeleton12 w608_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w608_6 : List Int := [6,-1,-6,-6,1,1,-6,-6,1,-6,1,-6]
private theorem k608_6 : ClosedSkeleton12 w608_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w608_7 : List Int := [6,-1,6,6,1,1,-6,-6,1,-6,1,-6]
private theorem k608_7 : ClosedSkeleton12 w608_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w608_8 : List Int := [-1,6,6,1,-6,1,-6,-6,1,-6,1,-6]
private theorem k608_8 : ClosedSkeleton12 w608_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w608_9 : List Int := [-6,-6,-6,-6,-6,1,-6,-6,1,-6,1,-6]
private theorem k608_9 : ClosedSkeleton12 w608_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket608 : List (List Int) := [w608_0,w608_1,w608_2,w608_3,w608_4,w608_5,w608_6,w608_7,w608_8,w608_9]
private theorem cov608 : dfaShardWords suffix608 6 = bucket608 := by decide +kernel
theorem close608 (v : List Int) (hv : v ∈ dfaShardWords suffix608 6) : ClosedSkeleton12 v := by
  rw [cov608] at hv
  simp only [bucket608,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k608_0
  · exact hv.symm ▸ k608_1
  · exact hv.symm ▸ k608_2
  · exact hv.symm ▸ k608_3
  · exact hv.symm ▸ k608_4
  · exact hv.symm ▸ k608_5
  · exact hv.symm ▸ k608_6
  · exact hv.symm ▸ k608_7
  · exact hv.symm ▸ k608_8
  · exact hv.symm ▸ k608_9
#print axioms close608
end AK3.Cost13.Batch
