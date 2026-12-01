import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix46 : List Int := [-6,-1,-6,-6,-1,-1]
private def w46_0 : List Int := [-1,-6,1,6,-1,-1,-6,-1,-6,-6,-1,-1]
private theorem k46_0 : ClosedSkeleton12 w46_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w46_1 : List Int := [-6,1,1,-6,-6,-1,-6,-1,-6,-6,-1,-1]
private theorem k46_1 : ClosedSkeleton12 w46_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w46_2 : List Int := [1,1,-6,-6,-6,-1,-6,-1,-6,-6,-1,-1]
private theorem k46_2 : ClosedSkeleton12 w46_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w46_3 : List Int := [6,6,1,1,6,-1,-6,-1,-6,-6,-1,-1]
private theorem k46_3 : ClosedSkeleton12 w46_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w46_4 : List Int := [1,1,6,6,6,-1,-6,-1,-6,-6,-1,-1]
private theorem k46_4 : ClosedSkeleton12 w46_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w46_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w46_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w46_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w46_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w46_4 28 (by decide +kernel))
private def w46_5 : List Int := [-6,-1,-6,-6,1,1,-6,-1,-6,-6,-1,-1]
private theorem k46_5 : ClosedSkeleton12 w46_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w46_6 : List Int := [-1,6,6,1,6,1,-6,-1,-6,-6,-1,-1]
private theorem k46_6 : ClosedSkeleton12 w46_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w46_7 : List Int := [1,6,-1,-1,-1,-6,-6,-1,-6,-6,-1,-1]
private theorem k46_7 : ClosedSkeleton12 w46_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w46_8 : List Int := [-6,-6,1,6,-1,-6,-6,-1,-6,-6,-1,-1]
private theorem k46_8 : ClosedSkeleton12 w46_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w46_9 : List Int := [1,6,1,1,1,-6,-6,-1,-6,-6,-1,-1]
private theorem k46_9 : ClosedSkeleton12 w46_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w46_10 : List Int := [6,1,6,1,1,-6,-6,-1,-6,-6,-1,-1]
private theorem k46_10 : ClosedSkeleton12 w46_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w46_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w46_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w46_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w46_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w46_10 28 (by decide +kernel))
private def w46_11 : List Int := [-1,-1,-6,-1,-6,-6,-6,-1,-6,-6,-1,-1]
private theorem k46_11 : ClosedSkeleton12 w46_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w46_12 : List Int := [-1,-1,-6,1,-6,-6,-6,-1,-6,-6,-1,-1]
private theorem k46_12 : ClosedSkeleton12 w46_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket46 : List (List Int) := [w46_0,w46_1,w46_2,w46_3,w46_4,w46_5,w46_6,w46_7,w46_8,w46_9,w46_10,w46_11,w46_12]
private theorem cov46 : dfaShardWords suffix46 6 = bucket46 := by decide +kernel
theorem close46 (v : List Int) (hv : v ∈ dfaShardWords suffix46 6) : ClosedSkeleton12 v := by
  rw [cov46] at hv
  simp only [bucket46,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k46_0
  · exact hv.symm ▸ k46_1
  · exact hv.symm ▸ k46_2
  · exact hv.symm ▸ k46_3
  · exact hv.symm ▸ k46_4
  · exact hv.symm ▸ k46_5
  · exact hv.symm ▸ k46_6
  · exact hv.symm ▸ k46_7
  · exact hv.symm ▸ k46_8
  · exact hv.symm ▸ k46_9
  · exact hv.symm ▸ k46_10
  · exact hv.symm ▸ k46_11
  · exact hv.symm ▸ k46_12
#print axioms close46
end AK3.Cost13.Batch
