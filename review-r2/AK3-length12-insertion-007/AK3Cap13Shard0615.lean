import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix615 : List Int := [1,1,-6,-6,1,-6]
private def w615_0 : List Int := [6,-1,-1,-6,1,1,1,1,-6,-6,1,-6]
private theorem k615_0 : ClosedSkeleton12 w615_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w615_1 : List Int := [-6,-1,-6,-1,-6,1,1,1,-6,-6,1,-6]
private theorem k615_1 : ClosedSkeleton12 w615_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w615_2 : List Int := [-1,6,1,1,-6,1,1,1,-6,-6,1,-6]
private theorem k615_2 : ClosedSkeleton12 w615_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w615_3 : List Int := [1,6,1,1,6,1,1,1,-6,-6,1,-6]
private theorem k615_3 : ClosedSkeleton12 w615_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w615_4 : List Int := [6,1,6,1,6,1,1,1,-6,-6,1,-6]
private theorem k615_4 : ClosedSkeleton12 w615_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w615_5 : List Int := [-6,1,1,1,1,-6,1,1,-6,-6,1,-6]
private theorem k615_5 : ClosedSkeleton12 w615_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w615_6 : List Int := [1,1,-6,1,1,-6,1,1,-6,-6,1,-6]
private theorem k615_6 : ClosedSkeleton12 w615_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w615_7 : List Int := [-6,1,-6,-6,-1,6,1,1,-6,-6,1,-6]
private theorem k615_7 : ClosedSkeleton12 w615_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w615_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w615_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w615_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w615_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w615_7 28 (by decide +kernel))
private def w615_8 : List Int := [-1,-6,-1,6,-1,6,1,1,-6,-6,1,-6]
private theorem k615_8 : ClosedSkeleton12 w615_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w615_9 : List Int := [-6,1,-6,-6,1,6,1,1,-6,-6,1,-6]
private theorem k615_9 : ClosedSkeleton12 w615_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w615_10 : List Int := [-1,-6,-1,6,1,6,1,1,-6,-6,1,-6]
private theorem k615_10 : ClosedSkeleton12 w615_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w615_11 : List Int := [6,6,-1,-1,6,6,1,1,-6,-6,1,-6]
private theorem k615_11 : ClosedSkeleton12 w615_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w615_12 : List Int := [-1,6,6,-1,6,6,1,1,-6,-6,1,-6]
private theorem k615_12 : ClosedSkeleton12 w615_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket615 : List (List Int) := [w615_0,w615_1,w615_2,w615_3,w615_4,w615_5,w615_6,w615_7,w615_8,w615_9,w615_10,w615_11,w615_12]
private theorem cov615 : dfaShardWords suffix615 6 = bucket615 := by decide +kernel
theorem close615 (v : List Int) (hv : v ∈ dfaShardWords suffix615 6) : ClosedSkeleton12 v := by
  rw [cov615] at hv
  simp only [bucket615,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k615_0
  · exact hv.symm ▸ k615_1
  · exact hv.symm ▸ k615_2
  · exact hv.symm ▸ k615_3
  · exact hv.symm ▸ k615_4
  · exact hv.symm ▸ k615_5
  · exact hv.symm ▸ k615_6
  · exact hv.symm ▸ k615_7
  · exact hv.symm ▸ k615_8
  · exact hv.symm ▸ k615_9
  · exact hv.symm ▸ k615_10
  · exact hv.symm ▸ k615_11
  · exact hv.symm ▸ k615_12
#print axioms close615
end AK3.Cost13.Batch
