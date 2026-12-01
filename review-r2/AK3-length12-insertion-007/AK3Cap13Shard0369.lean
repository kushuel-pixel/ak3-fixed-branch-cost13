import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix369 : List Int := [-1,-1,6,1,-6,1]
private def w369_0 : List Int := [-6,1,1,-6,-1,-1,-1,-1,6,1,-6,1]
private theorem k369_0 : ClosedSkeleton12 w369_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w369_1 : List Int := [1,1,-6,-6,-1,-1,-1,-1,6,1,-6,1]
private theorem k369_1 : ClosedSkeleton12 w369_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w369_2 : List Int := [1,6,1,1,-6,-1,-1,-1,6,1,-6,1]
private theorem k369_2 : ClosedSkeleton12 w369_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w369_3 : List Int := [6,1,6,1,-6,-1,-1,-1,6,1,-6,1]
private theorem k369_3 : ClosedSkeleton12 w369_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w369_4 : List Int := [-6,1,-6,-1,6,-1,-1,-1,6,1,-6,1]
private theorem k369_4 : ClosedSkeleton12 w369_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w369_5 : List Int := [6,1,-6,1,6,-1,-1,-1,6,1,-6,1]
private theorem k369_5 : ClosedSkeleton12 w369_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w369_6 : List Int := [1,1,6,-1,-1,-6,-1,-1,6,1,-6,1]
private theorem k369_6 : ClosedSkeleton12 w369_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w369_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w369_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w369_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w369_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w369_6 28 (by decide +kernel))
private def w369_7 : List Int := [1,6,-1,-6,-1,-6,-1,-1,6,1,-6,1]
private theorem k369_7 : ClosedSkeleton12 w369_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w369_8 : List Int := [-6,-1,6,6,1,-6,-1,-1,6,1,-6,1]
private theorem k369_8 : ClosedSkeleton12 w369_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w369_9 : List Int := [-1,-6,-6,1,-6,-6,-1,-1,6,1,-6,1]
private theorem k369_9 : ClosedSkeleton12 w369_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w369_10 : List Int := [1,1,6,-1,-1,6,-1,-1,6,1,-6,1]
private theorem k369_10 : ClosedSkeleton12 w369_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w369_11 : List Int := [1,6,-1,-6,-1,6,-1,-1,6,1,-6,1]
private theorem k369_11 : ClosedSkeleton12 w369_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w369_12 : List Int := [-6,-1,6,6,1,6,-1,-1,6,1,-6,1]
private theorem k369_12 : ClosedSkeleton12 w369_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w369_13 : List Int := [-1,-6,-6,1,6,6,-1,-1,6,1,-6,1]
private theorem k369_13 : ClosedSkeleton12 w369_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket369 : List (List Int) := [w369_0,w369_1,w369_2,w369_3,w369_4,w369_5,w369_6,w369_7,w369_8,w369_9,w369_10,w369_11,w369_12,w369_13]
private theorem cov369 : dfaShardWords suffix369 6 = bucket369 := by decide +kernel
theorem close369 (v : List Int) (hv : v ∈ dfaShardWords suffix369 6) : ClosedSkeleton12 v := by
  rw [cov369] at hv
  simp only [bucket369,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k369_0
  · exact hv.symm ▸ k369_1
  · exact hv.symm ▸ k369_2
  · exact hv.symm ▸ k369_3
  · exact hv.symm ▸ k369_4
  · exact hv.symm ▸ k369_5
  · exact hv.symm ▸ k369_6
  · exact hv.symm ▸ k369_7
  · exact hv.symm ▸ k369_8
  · exact hv.symm ▸ k369_9
  · exact hv.symm ▸ k369_10
  · exact hv.symm ▸ k369_11
  · exact hv.symm ▸ k369_12
  · exact hv.symm ▸ k369_13
#print axioms close369
end AK3.Cost13.Batch
