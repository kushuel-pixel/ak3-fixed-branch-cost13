import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix262 : List Int := [-6,-1,6,1,1,1]
private def w262_0 : List Int := [-1,-1,-1,-1,-1,-1,-6,-1,6,1,1,1]
private theorem k262_0 : ClosedSkeleton12 w262_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w262_1 : List Int := [-6,1,1,6,-1,-1,-6,-1,6,1,1,1]
private theorem k262_1 : ClosedSkeleton12 w262_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w262_2 : List Int := [6,1,6,-1,-6,-1,-6,-1,6,1,1,1]
private theorem k262_2 : ClosedSkeleton12 w262_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w262_3 : List Int := [1,-6,-1,-1,6,-1,-6,-1,6,1,1,1]
private theorem k262_3 : ClosedSkeleton12 w262_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w262_4 : List Int := [1,-6,1,1,6,-1,-6,-1,6,1,1,1]
private theorem k262_4 : ClosedSkeleton12 w262_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w262_5 : List Int := [1,1,1,1,1,1,-6,-1,6,1,1,1]
private theorem k262_5 : ClosedSkeleton12 w262_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w262_6 : List Int := [6,6,-1,-6,-6,1,-6,-1,6,1,1,1]
private theorem k262_6 : ClosedSkeleton12 w262_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w262_7 : List Int := [1,6,1,-6,-1,-6,-6,-1,6,1,1,1]
private theorem k262_7 : ClosedSkeleton12 w262_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w262_8 : List Int := [6,-1,-6,-6,1,-6,-6,-1,6,1,1,1]
private theorem k262_8 : ClosedSkeleton12 w262_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w262_9 : List Int := [6,-1,6,6,1,-6,-6,-1,6,1,1,1]
private theorem k262_9 : ClosedSkeleton12 w262_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w262_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w262_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w262_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w262_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w262_9 28 (by decide +kernel))
private def w262_10 : List Int := [-1,6,6,1,-6,-6,-6,-1,6,1,1,1]
private theorem k262_10 : ClosedSkeleton12 w262_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w262_11 : List Int := [-6,-6,-6,-6,-6,-6,-6,-1,6,1,1,1]
private theorem k262_11 : ClosedSkeleton12 w262_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket262 : List (List Int) := [w262_0,w262_1,w262_2,w262_3,w262_4,w262_5,w262_6,w262_7,w262_8,w262_9,w262_10,w262_11]
private theorem cov262 : dfaShardWords suffix262 6 = bucket262 := by decide +kernel
theorem close262 (v : List Int) (hv : v ∈ dfaShardWords suffix262 6) : ClosedSkeleton12 v := by
  rw [cov262] at hv
  simp only [bucket262,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k262_0
  · exact hv.symm ▸ k262_1
  · exact hv.symm ▸ k262_2
  · exact hv.symm ▸ k262_3
  · exact hv.symm ▸ k262_4
  · exact hv.symm ▸ k262_5
  · exact hv.symm ▸ k262_6
  · exact hv.symm ▸ k262_7
  · exact hv.symm ▸ k262_8
  · exact hv.symm ▸ k262_9
  · exact hv.symm ▸ k262_10
  · exact hv.symm ▸ k262_11
#print axioms close262
end AK3.Cost13.Batch
