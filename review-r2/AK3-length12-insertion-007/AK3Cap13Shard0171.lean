import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix171 : List Int := [-1,-1,-6,-1,6,-1]
private def w171_0 : List Int := [-6,-1,-1,6,-1,-1,-1,-1,-6,-1,6,-1]
private theorem k171_0 : ClosedSkeleton12 w171_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w171_1 : List Int := [6,1,-6,-1,-6,-1,-1,-1,-6,-1,6,-1]
private theorem k171_1 : ClosedSkeleton12 w171_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w171_2 : List Int := [6,6,1,-6,-6,-1,-1,-1,-6,-1,6,-1]
private theorem k171_2 : ClosedSkeleton12 w171_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w171_3 : List Int := [-1,-6,1,1,6,-1,-1,-1,-6,-1,6,-1]
private theorem k171_3 : ClosedSkeleton12 w171_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w171_4 : List Int := [1,6,1,6,-1,-6,-1,-1,-6,-1,6,-1]
private theorem k171_4 : ClosedSkeleton12 w171_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w171_5 : List Int := [6,1,6,6,-1,-6,-1,-1,-6,-1,6,-1]
private theorem k171_5 : ClosedSkeleton12 w171_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w171_6 : List Int := [-1,6,-1,-6,1,-6,-1,-1,-6,-1,6,-1]
private theorem k171_6 : ClosedSkeleton12 w171_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w171_7 : List Int := [1,6,-1,6,1,-6,-1,-1,-6,-1,6,-1]
private theorem k171_7 : ClosedSkeleton12 w171_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w171_8 : List Int := [6,6,-1,-1,-6,-6,-1,-1,-6,-1,6,-1]
private theorem k171_8 : ClosedSkeleton12 w171_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w171_9 : List Int := [-1,6,6,-1,-6,-6,-1,-1,-6,-1,6,-1]
private theorem k171_9 : ClosedSkeleton12 w171_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w171_10 : List Int := [-6,1,1,1,1,6,-1,-1,-6,-1,6,-1]
private theorem k171_10 : ClosedSkeleton12 w171_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w171_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w171_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w171_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w171_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w171_10 28 (by decide +kernel))
private def w171_11 : List Int := [1,1,-6,1,1,6,-1,-1,-6,-1,6,-1]
private theorem k171_11 : ClosedSkeleton12 w171_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket171 : List (List Int) := [w171_0,w171_1,w171_2,w171_3,w171_4,w171_5,w171_6,w171_7,w171_8,w171_9,w171_10,w171_11]
private theorem cov171 : dfaShardWords suffix171 6 = bucket171 := by decide +kernel
theorem close171 (v : List Int) (hv : v ∈ dfaShardWords suffix171 6) : ClosedSkeleton12 v := by
  rw [cov171] at hv
  simp only [bucket171,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k171_0
  · exact hv.symm ▸ k171_1
  · exact hv.symm ▸ k171_2
  · exact hv.symm ▸ k171_3
  · exact hv.symm ▸ k171_4
  · exact hv.symm ▸ k171_5
  · exact hv.symm ▸ k171_6
  · exact hv.symm ▸ k171_7
  · exact hv.symm ▸ k171_8
  · exact hv.symm ▸ k171_9
  · exact hv.symm ▸ k171_10
  · exact hv.symm ▸ k171_11
#print axioms close171
end AK3.Cost13.Batch
