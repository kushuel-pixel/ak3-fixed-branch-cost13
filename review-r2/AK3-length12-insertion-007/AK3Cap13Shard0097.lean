import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix97 : List Int := [1,-6,-6,-1,-6,-1]
private def w97_0 : List Int := [1,6,1,6,1,1,1,-6,-6,-1,-6,-1]
private theorem k97_0 : ClosedSkeleton12 w97_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w97_1 : List Int := [6,1,6,6,1,1,1,-6,-6,-1,-6,-1]
private theorem k97_1 : ClosedSkeleton12 w97_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w97_2 : List Int := [-1,-6,-6,-1,-6,1,1,-6,-6,-1,-6,-1]
private theorem k97_2 : ClosedSkeleton12 w97_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w97_3 : List Int := [1,-6,-6,-1,6,1,1,-6,-6,-1,-6,-1]
private theorem k97_3 : ClosedSkeleton12 w97_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w97_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w97_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w97_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w97_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w97_3 28 (by decide +kernel))
private def w97_4 : List Int := [-1,-1,-1,-6,1,-6,1,-6,-6,-1,-6,-1]
private theorem k97_4 : ClosedSkeleton12 w97_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w97_5 : List Int := [1,1,1,-6,1,-6,1,-6,-6,-1,-6,-1]
private theorem k97_5 : ClosedSkeleton12 w97_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w97_6 : List Int := [-6,1,-6,-6,-6,-6,1,-6,-6,-1,-6,-1]
private theorem k97_6 : ClosedSkeleton12 w97_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w97_7 : List Int := [-6,1,6,-1,-1,6,1,-6,-6,-1,-6,-1]
private theorem k97_7 : ClosedSkeleton12 w97_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w97_8 : List Int := [6,6,1,6,-1,6,1,-6,-6,-1,-6,-1]
private theorem k97_8 : ClosedSkeleton12 w97_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w97_9 : List Int := [-6,1,6,1,1,6,1,-6,-6,-1,-6,-1]
private theorem k97_9 : ClosedSkeleton12 w97_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w97_10 : List Int := [6,6,1,6,1,6,1,-6,-6,-1,-6,-1]
private theorem k97_10 : ClosedSkeleton12 w97_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w97_11 : List Int := [1,1,-6,-1,6,6,1,-6,-6,-1,-6,-1]
private theorem k97_11 : ClosedSkeleton12 w97_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket97 : List (List Int) := [w97_0,w97_1,w97_2,w97_3,w97_4,w97_5,w97_6,w97_7,w97_8,w97_9,w97_10,w97_11]
private theorem cov97 : dfaShardWords suffix97 6 = bucket97 := by decide +kernel
theorem close97 (v : List Int) (hv : v ∈ dfaShardWords suffix97 6) : ClosedSkeleton12 v := by
  rw [cov97] at hv
  simp only [bucket97,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k97_0
  · exact hv.symm ▸ k97_1
  · exact hv.symm ▸ k97_2
  · exact hv.symm ▸ k97_3
  · exact hv.symm ▸ k97_4
  · exact hv.symm ▸ k97_5
  · exact hv.symm ▸ k97_6
  · exact hv.symm ▸ k97_7
  · exact hv.symm ▸ k97_8
  · exact hv.symm ▸ k97_9
  · exact hv.symm ▸ k97_10
  · exact hv.symm ▸ k97_11
#print axioms close97
end AK3.Cost13.Batch
