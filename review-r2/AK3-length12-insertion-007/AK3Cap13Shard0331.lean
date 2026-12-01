import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix331 : List Int := [1,6,-1,-1,-6,1]
private def w331_0 : List Int := [-1,6,1,1,1,1,1,6,-1,-1,-6,1]
private theorem k331_0 : ClosedSkeleton12 w331_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w331_1 : List Int := [-6,-6,-6,-1,6,1,1,6,-1,-1,-6,1]
private theorem k331_1 : ClosedSkeleton12 w331_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w331_2 : List Int := [6,6,6,-1,6,1,1,6,-1,-1,-6,1]
private theorem k331_2 : ClosedSkeleton12 w331_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w331_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w331_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w331_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w331_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w331_2 28 (by decide +kernel))
private def w331_3 : List Int := [-1,-6,-6,-1,-1,-6,1,6,-1,-1,-6,1]
private theorem k331_3 : ClosedSkeleton12 w331_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w331_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w331_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w331_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w331_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w331_3 28 (by decide +kernel))
private def w331_4 : List Int := [-6,1,1,-6,1,-6,1,6,-1,-1,-6,1]
private theorem k331_4 : ClosedSkeleton12 w331_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w331_5 : List Int := [1,1,-6,-6,1,-6,1,6,-1,-1,-6,1]
private theorem k331_5 : ClosedSkeleton12 w331_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w331_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w331_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w331_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w331_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w331_5 28 (by decide +kernel))
private def w331_6 : List Int := [-1,6,-1,-1,-6,-6,1,6,-1,-1,-6,1]
private theorem k331_6 : ClosedSkeleton12 w331_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w331_7 : List Int := [-6,-1,-6,1,-6,-6,1,6,-1,-1,-6,1]
private theorem k331_7 : ClosedSkeleton12 w331_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w331_8 : List Int := [-1,-6,-6,-1,-1,6,1,6,-1,-1,-6,1]
private theorem k331_8 : ClosedSkeleton12 w331_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w331_9 : List Int := [-6,1,1,-6,1,6,1,6,-1,-1,-6,1]
private theorem k331_9 : ClosedSkeleton12 w331_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w331_10 : List Int := [1,1,-6,-6,1,6,1,6,-1,-1,-6,1]
private theorem k331_10 : ClosedSkeleton12 w331_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w331_11 : List Int := [-1,6,-1,-1,6,6,1,6,-1,-1,-6,1]
private theorem k331_11 : ClosedSkeleton12 w331_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w331_12 : List Int := [-6,-1,-6,1,6,6,1,6,-1,-1,-6,1]
private theorem k331_12 : ClosedSkeleton12 w331_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket331 : List (List Int) := [w331_0,w331_1,w331_2,w331_3,w331_4,w331_5,w331_6,w331_7,w331_8,w331_9,w331_10,w331_11,w331_12]
private theorem cov331 : dfaShardWords suffix331 6 = bucket331 := by decide +kernel
theorem close331 (v : List Int) (hv : v ∈ dfaShardWords suffix331 6) : ClosedSkeleton12 v := by
  rw [cov331] at hv
  simp only [bucket331,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k331_0
  · exact hv.symm ▸ k331_1
  · exact hv.symm ▸ k331_2
  · exact hv.symm ▸ k331_3
  · exact hv.symm ▸ k331_4
  · exact hv.symm ▸ k331_5
  · exact hv.symm ▸ k331_6
  · exact hv.symm ▸ k331_7
  · exact hv.symm ▸ k331_8
  · exact hv.symm ▸ k331_9
  · exact hv.symm ▸ k331_10
  · exact hv.symm ▸ k331_11
  · exact hv.symm ▸ k331_12
#print axioms close331
end AK3.Cost13.Batch
