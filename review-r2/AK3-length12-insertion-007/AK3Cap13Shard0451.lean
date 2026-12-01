import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix451 : List Int := [-6,-1,6,1,6,1]
private def w451_0 : List Int := [6,1,-6,-1,-1,-1,-6,-1,6,1,6,1]
private theorem k451_0 : ClosedSkeleton12 w451_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w451_1 : List Int := [6,6,1,-6,-1,-1,-6,-1,6,1,6,1]
private theorem k451_1 : ClosedSkeleton12 w451_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w451_2 : List Int := [1,1,6,-1,-6,-1,-6,-1,6,1,6,1]
private theorem k451_2 : ClosedSkeleton12 w451_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w451_3 : List Int := [1,6,-1,-6,-6,-1,-6,-1,6,1,6,1]
private theorem k451_3 : ClosedSkeleton12 w451_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w451_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w451_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w451_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w451_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w451_3 28 (by decide +kernel))
private def w451_4 : List Int := [-1,-1,6,-1,6,-1,-6,-1,6,1,6,1]
private theorem k451_4 : ClosedSkeleton12 w451_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w451_5 : List Int := [-1,6,-1,6,6,-1,-6,-1,6,1,6,1]
private theorem k451_5 : ClosedSkeleton12 w451_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w451_6 : List Int := [6,1,-6,1,1,1,-6,-1,6,1,6,1]
private theorem k451_6 : ClosedSkeleton12 w451_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w451_7 : List Int := [1,1,-6,-1,-6,1,-6,-1,6,1,6,1]
private theorem k451_7 : ClosedSkeleton12 w451_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w451_8 : List Int := [-1,-6,-1,6,6,1,-6,-1,6,1,6,1]
private theorem k451_8 : ClosedSkeleton12 w451_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w451_9 : List Int := [6,1,1,-6,-1,-6,-6,-1,6,1,6,1]
private theorem k451_9 : ClosedSkeleton12 w451_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w451_10 : List Int := [6,1,1,6,-1,-6,-6,-1,6,1,6,1]
private theorem k451_10 : ClosedSkeleton12 w451_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w451_11 : List Int := [6,6,6,6,1,-6,-6,-1,6,1,6,1]
private theorem k451_11 : ClosedSkeleton12 w451_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w451_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w451_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w451_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w451_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w451_11 28 (by decide +kernel))
private def w451_12 : List Int := [1,6,-1,-1,-6,-6,-6,-1,6,1,6,1]
private theorem k451_12 : ClosedSkeleton12 w451_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket451 : List (List Int) := [w451_0,w451_1,w451_2,w451_3,w451_4,w451_5,w451_6,w451_7,w451_8,w451_9,w451_10,w451_11,w451_12]
private theorem cov451 : dfaShardWords suffix451 6 = bucket451 := by decide +kernel
theorem close451 (v : List Int) (hv : v ∈ dfaShardWords suffix451 6) : ClosedSkeleton12 v := by
  rw [cov451] at hv
  simp only [bucket451,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k451_0
  · exact hv.symm ▸ k451_1
  · exact hv.symm ▸ k451_2
  · exact hv.symm ▸ k451_3
  · exact hv.symm ▸ k451_4
  · exact hv.symm ▸ k451_5
  · exact hv.symm ▸ k451_6
  · exact hv.symm ▸ k451_7
  · exact hv.symm ▸ k451_8
  · exact hv.symm ▸ k451_9
  · exact hv.symm ▸ k451_10
  · exact hv.symm ▸ k451_11
  · exact hv.symm ▸ k451_12
#print axioms close451
end AK3.Cost13.Batch
