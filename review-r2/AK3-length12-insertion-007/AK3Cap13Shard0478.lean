import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix478 : List Int := [-6,-1,6,6,6,1]
private def w478_0 : List Int := [-1,-6,-6,-1,-1,-1,-6,-1,6,6,6,1]
private theorem k478_0 : ClosedSkeleton12 w478_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w478_1 : List Int := [-1,6,-1,-1,-6,-1,-6,-1,6,6,6,1]
private theorem k478_1 : ClosedSkeleton12 w478_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w478_2 : List Int := [-6,-1,-6,1,-6,-1,-6,-1,6,6,6,1]
private theorem k478_2 : ClosedSkeleton12 w478_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w478_3 : List Int := [-1,6,-1,-1,6,-1,-6,-1,6,6,6,1]
private theorem k478_3 : ClosedSkeleton12 w478_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w478_4 : List Int := [-6,-1,-6,1,6,-1,-6,-1,6,6,6,1]
private theorem k478_4 : ClosedSkeleton12 w478_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w478_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w478_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w478_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w478_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w478_4 28 (by decide +kernel))
private def w478_5 : List Int := [-1,-6,-6,1,1,1,-6,-1,6,6,6,1]
private theorem k478_5 : ClosedSkeleton12 w478_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w478_6 : List Int := [1,6,1,1,-6,1,-6,-1,6,6,6,1]
private theorem k478_6 : ClosedSkeleton12 w478_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w478_7 : List Int := [6,1,6,1,-6,1,-6,-1,6,6,6,1]
private theorem k478_7 : ClosedSkeleton12 w478_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w478_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w478_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w478_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w478_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w478_7 28 (by decide +kernel))
private def w478_8 : List Int := [-6,1,-6,-1,6,1,-6,-1,6,6,6,1]
private theorem k478_8 : ClosedSkeleton12 w478_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w478_9 : List Int := [6,1,-6,1,6,1,-6,-1,6,6,6,1]
private theorem k478_9 : ClosedSkeleton12 w478_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w478_10 : List Int := [-6,-1,-1,-1,-1,-6,-6,-1,6,6,6,1]
private theorem k478_10 : ClosedSkeleton12 w478_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w478_11 : List Int := [-1,-1,-1,-1,-6,-6,-6,-1,6,6,6,1]
private theorem k478_11 : ClosedSkeleton12 w478_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket478 : List (List Int) := [w478_0,w478_1,w478_2,w478_3,w478_4,w478_5,w478_6,w478_7,w478_8,w478_9,w478_10,w478_11]
private theorem cov478 : dfaShardWords suffix478 6 = bucket478 := by decide +kernel
theorem close478 (v : List Int) (hv : v ∈ dfaShardWords suffix478 6) : ClosedSkeleton12 v := by
  rw [cov478] at hv
  simp only [bucket478,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k478_0
  · exact hv.symm ▸ k478_1
  · exact hv.symm ▸ k478_2
  · exact hv.symm ▸ k478_3
  · exact hv.symm ▸ k478_4
  · exact hv.symm ▸ k478_5
  · exact hv.symm ▸ k478_6
  · exact hv.symm ▸ k478_7
  · exact hv.symm ▸ k478_8
  · exact hv.symm ▸ k478_9
  · exact hv.symm ▸ k478_10
  · exact hv.symm ▸ k478_11
#print axioms close478
end AK3.Cost13.Batch
