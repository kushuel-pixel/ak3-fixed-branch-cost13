import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix207 : List Int := [-1,-1,6,1,6,-1]
private def w207_0 : List Int := [6,6,-1,6,6,-1,-1,-1,6,1,6,-1]
private theorem k207_0 : ClosedSkeleton12 w207_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w207_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w207_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w207_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w207_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w207_0 28 (by decide +kernel))
private def w207_1 : List Int := [-1,6,6,6,6,-1,-1,-1,6,1,6,-1]
private theorem k207_1 : ClosedSkeleton12 w207_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w207_2 : List Int := [1,-6,-1,-6,-1,-6,-1,-1,6,1,6,-1]
private theorem k207_2 : ClosedSkeleton12 w207_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w207_3 : List Int := [1,-6,1,-6,-1,-6,-1,-1,6,1,6,-1]
private theorem k207_3 : ClosedSkeleton12 w207_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w207_4 : List Int := [-1,-1,6,1,1,-6,-1,-1,6,1,6,-1]
private theorem k207_4 : ClosedSkeleton12 w207_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w207_5 : List Int := [6,1,-6,-6,1,-6,-1,-1,6,1,6,-1]
private theorem k207_5 : ClosedSkeleton12 w207_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w207_6 : List Int := [-1,-6,-1,-6,-1,6,-1,-1,6,1,6,-1]
private theorem k207_6 : ClosedSkeleton12 w207_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w207_7 : List Int := [-6,1,6,6,-1,6,-1,-1,6,1,6,-1]
private theorem k207_7 : ClosedSkeleton12 w207_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w207_8 : List Int := [1,6,1,6,1,6,-1,-1,6,1,6,-1]
private theorem k207_8 : ClosedSkeleton12 w207_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w207_9 : List Int := [6,1,6,6,1,6,-1,-1,6,1,6,-1]
private theorem k207_9 : ClosedSkeleton12 w207_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w207_10 : List Int := [1,-6,-6,-1,6,6,-1,-1,6,1,6,-1]
private theorem k207_10 : ClosedSkeleton12 w207_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket207 : List (List Int) := [w207_0,w207_1,w207_2,w207_3,w207_4,w207_5,w207_6,w207_7,w207_8,w207_9,w207_10]
private theorem cov207 : dfaShardWords suffix207 6 = bucket207 := by decide +kernel
theorem close207 (v : List Int) (hv : v ∈ dfaShardWords suffix207 6) : ClosedSkeleton12 v := by
  rw [cov207] at hv
  simp only [bucket207,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k207_0
  · exact hv.symm ▸ k207_1
  · exact hv.symm ▸ k207_2
  · exact hv.symm ▸ k207_3
  · exact hv.symm ▸ k207_4
  · exact hv.symm ▸ k207_5
  · exact hv.symm ▸ k207_6
  · exact hv.symm ▸ k207_7
  · exact hv.symm ▸ k207_8
  · exact hv.symm ▸ k207_9
  · exact hv.symm ▸ k207_10
#print axioms close207
end AK3.Cost13.Batch
