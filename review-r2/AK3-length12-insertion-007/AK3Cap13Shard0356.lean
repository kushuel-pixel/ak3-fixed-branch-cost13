import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix356 : List Int := [-6,-6,1,1,-6,1]
private def w356_0 : List Int := [6,-1,-1,-1,-1,-1,-6,-6,1,1,-6,1]
private theorem k356_0 : ClosedSkeleton12 w356_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w356_1 : List Int := [-1,-6,1,-6,-1,-1,-6,-6,1,1,-6,1]
private theorem k356_1 : ClosedSkeleton12 w356_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w356_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w356_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w356_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w356_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w356_1 28 (by decide +kernel))
private def w356_2 : List Int := [-6,-6,1,1,-6,-1,-6,-6,1,1,-6,1]
private theorem k356_2 : ClosedSkeleton12 w356_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w356_3 : List Int := [6,1,1,-6,-6,-1,-6,-6,1,1,-6,1]
private theorem k356_3 : ClosedSkeleton12 w356_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w356_4 : List Int := [-6,-6,1,1,6,-1,-6,-6,1,1,-6,1]
private theorem k356_4 : ClosedSkeleton12 w356_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w356_5 : List Int := [6,1,1,6,6,-1,-6,-6,1,1,-6,1]
private theorem k356_5 : ClosedSkeleton12 w356_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w356_6 : List Int := [6,-1,-6,-6,1,1,-6,-6,1,1,-6,1]
private theorem k356_6 : ClosedSkeleton12 w356_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w356_7 : List Int := [6,-1,6,6,1,1,-6,-6,1,1,-6,1]
private theorem k356_7 : ClosedSkeleton12 w356_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w356_8 : List Int := [-1,6,6,1,-6,1,-6,-6,1,1,-6,1]
private theorem k356_8 : ClosedSkeleton12 w356_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w356_9 : List Int := [-6,-6,-6,-6,-6,1,-6,-6,1,1,-6,1]
private theorem k356_9 : ClosedSkeleton12 w356_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket356 : List (List Int) := [w356_0,w356_1,w356_2,w356_3,w356_4,w356_5,w356_6,w356_7,w356_8,w356_9]
private theorem cov356 : dfaShardWords suffix356 6 = bucket356 := by decide +kernel
theorem close356 (v : List Int) (hv : v ∈ dfaShardWords suffix356 6) : ClosedSkeleton12 v := by
  rw [cov356] at hv
  simp only [bucket356,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k356_0
  · exact hv.symm ▸ k356_1
  · exact hv.symm ▸ k356_2
  · exact hv.symm ▸ k356_3
  · exact hv.symm ▸ k356_4
  · exact hv.symm ▸ k356_5
  · exact hv.symm ▸ k356_6
  · exact hv.symm ▸ k356_7
  · exact hv.symm ▸ k356_8
  · exact hv.symm ▸ k356_9
#print axioms close356
end AK3.Cost13.Batch
