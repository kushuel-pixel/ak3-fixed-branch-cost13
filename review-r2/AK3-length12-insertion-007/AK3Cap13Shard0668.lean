import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix668 : List Int := [6,-1,6,-1,-6,-6]
private def w668_0 : List Int := [-6,-1,-1,-6,-1,-1,6,-1,6,-1,-6,-6]
private theorem k668_0 : ClosedSkeleton12 w668_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w668_1 : List Int := [-6,-1,-6,-1,-6,-1,6,-1,6,-1,-6,-6]
private theorem k668_1 : ClosedSkeleton12 w668_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w668_2 : List Int := [-1,6,1,1,-6,-1,6,-1,6,-1,-6,-6]
private theorem k668_2 : ClosedSkeleton12 w668_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w668_3 : List Int := [1,6,1,1,6,-1,6,-1,6,-1,-6,-6]
private theorem k668_3 : ClosedSkeleton12 w668_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w668_4 : List Int := [6,1,6,1,6,-1,6,-1,6,-1,-6,-6]
private theorem k668_4 : ClosedSkeleton12 w668_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w668_5 : List Int := [-1,-6,1,1,-6,1,6,-1,6,-1,-6,-6]
private theorem k668_5 : ClosedSkeleton12 w668_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w668_6 : List Int := [-6,1,6,-1,6,1,6,-1,6,-1,-6,-6]
private theorem k668_6 : ClosedSkeleton12 w668_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w668_7 : List Int := [-6,1,6,1,6,1,6,-1,6,-1,-6,-6]
private theorem k668_7 : ClosedSkeleton12 w668_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w668_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w668_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w668_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w668_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w668_7 28 (by decide +kernel))
private def w668_8 : List Int := [6,6,1,6,6,1,6,-1,6,-1,-6,-6]
private theorem k668_8 : ClosedSkeleton12 w668_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w668_9 : List Int := [-1,-1,6,-1,-1,6,6,-1,6,-1,-6,-6]
private theorem k668_9 : ClosedSkeleton12 w668_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w668_10 : List Int := [-1,6,-1,6,-1,6,6,-1,6,-1,-6,-6]
private theorem k668_10 : ClosedSkeleton12 w668_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w668_11 : List Int := [1,-6,-1,-6,1,6,6,-1,6,-1,-6,-6]
private theorem k668_11 : ClosedSkeleton12 w668_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w668_12 : List Int := [1,-6,1,-6,1,6,6,-1,6,-1,-6,-6]
private theorem k668_12 : ClosedSkeleton12 w668_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w668_13 : List Int := [-6,-6,-1,-1,6,6,6,-1,6,-1,-6,-6]
private theorem k668_13 : ClosedSkeleton12 w668_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket668 : List (List Int) := [w668_0,w668_1,w668_2,w668_3,w668_4,w668_5,w668_6,w668_7,w668_8,w668_9,w668_10,w668_11,w668_12,w668_13]
private theorem cov668 : dfaShardWords suffix668 6 = bucket668 := by decide +kernel
theorem close668 (v : List Int) (hv : v ∈ dfaShardWords suffix668 6) : ClosedSkeleton12 v := by
  rw [cov668] at hv
  simp only [bucket668,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k668_0
  · exact hv.symm ▸ k668_1
  · exact hv.symm ▸ k668_2
  · exact hv.symm ▸ k668_3
  · exact hv.symm ▸ k668_4
  · exact hv.symm ▸ k668_5
  · exact hv.symm ▸ k668_6
  · exact hv.symm ▸ k668_7
  · exact hv.symm ▸ k668_8
  · exact hv.symm ▸ k668_9
  · exact hv.symm ▸ k668_10
  · exact hv.symm ▸ k668_11
  · exact hv.symm ▸ k668_12
  · exact hv.symm ▸ k668_13
#print axioms close668
end AK3.Cost13.Batch
