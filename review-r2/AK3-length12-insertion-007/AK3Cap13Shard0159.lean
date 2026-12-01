import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix159 : List Int := [-1,-6,-6,-6,-6,-1]
private def w159_0 : List Int := [-1,-1,-1,6,-1,-1,-1,-6,-6,-6,-6,-1]
private theorem k159_0 : ClosedSkeleton12 w159_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w159_1 : List Int := [1,1,1,6,-1,-1,-1,-6,-6,-6,-6,-1]
private theorem k159_1 : ClosedSkeleton12 w159_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w159_2 : List Int := [6,-1,-6,-6,-6,-1,-1,-6,-6,-6,-6,-1]
private theorem k159_2 : ClosedSkeleton12 w159_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w159_3 : List Int := [6,-1,6,6,6,-1,-1,-6,-6,-6,-6,-1]
private theorem k159_3 : ClosedSkeleton12 w159_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w159_4 : List Int := [1,-6,-6,-1,-1,-6,-1,-6,-6,-6,-6,-1]
private theorem k159_4 : ClosedSkeleton12 w159_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w159_5 : List Int := [-1,-1,-6,-6,1,-6,-1,-6,-6,-6,-6,-1]
private theorem k159_5 : ClosedSkeleton12 w159_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w159_6 : List Int := [-6,1,-6,1,-6,-6,-1,-6,-6,-6,-6,-1]
private theorem k159_6 : ClosedSkeleton12 w159_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w159_7 : List Int := [-6,-6,1,-6,-6,-6,-1,-6,-6,-6,-6,-1]
private theorem k159_7 : ClosedSkeleton12 w159_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w159_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w159_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w159_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w159_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w159_7 28 (by decide +kernel))
private def w159_8 : List Int := [-6,-1,-1,-6,1,6,-1,-6,-6,-6,-6,-1]
private theorem k159_8 : ClosedSkeleton12 w159_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w159_9 : List Int := [1,6,-1,-1,6,6,-1,-6,-6,-6,-6,-1]
private theorem k159_9 : ClosedSkeleton12 w159_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w159_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w159_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w159_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w159_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w159_9 28 (by decide +kernel))
private def w159_10 : List Int := [-6,-6,1,6,6,6,-1,-6,-6,-6,-6,-1]
private theorem k159_10 : ClosedSkeleton12 w159_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket159 : List (List Int) := [w159_0,w159_1,w159_2,w159_3,w159_4,w159_5,w159_6,w159_7,w159_8,w159_9,w159_10]
private theorem cov159 : dfaShardWords suffix159 6 = bucket159 := by decide +kernel
theorem close159 (v : List Int) (hv : v ∈ dfaShardWords suffix159 6) : ClosedSkeleton12 v := by
  rw [cov159] at hv
  simp only [bucket159,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k159_0
  · exact hv.symm ▸ k159_1
  · exact hv.symm ▸ k159_2
  · exact hv.symm ▸ k159_3
  · exact hv.symm ▸ k159_4
  · exact hv.symm ▸ k159_5
  · exact hv.symm ▸ k159_6
  · exact hv.symm ▸ k159_7
  · exact hv.symm ▸ k159_8
  · exact hv.symm ▸ k159_9
  · exact hv.symm ▸ k159_10
#print axioms close159
end AK3.Cost13.Batch
