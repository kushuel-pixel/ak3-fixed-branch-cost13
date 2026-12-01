import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix2 : List Int := [6,-1,-1,-1,-1,-1]
private def w2_0 : List Int := [-1,-1,-6,-1,-1,-1,6,-1,-1,-1,-1,-1]
private theorem k2_0 : ClosedSkeleton12 w2_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w2_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w2_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w2_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w2_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w2_0 28 (by decide +kernel))
private def w2_1 : List Int := [1,1,1,1,-6,-1,6,-1,-1,-1,-1,-1]
private theorem k2_1 : ClosedSkeleton12 w2_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w2_2 : List Int := [-1,-1,-6,1,1,1,6,-1,-1,-1,-1,-1]
private theorem k2_2 : ClosedSkeleton12 w2_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w2_3 : List Int := [1,1,1,1,-6,1,6,-1,-1,-1,-1,-1]
private theorem k2_3 : ClosedSkeleton12 w2_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w2_4 : List Int := [1,6,-1,-1,-1,6,6,-1,-1,-1,-1,-1]
private theorem k2_4 : ClosedSkeleton12 w2_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w2_5 : List Int := [-6,-6,1,6,-1,6,6,-1,-1,-1,-1,-1]
private theorem k2_5 : ClosedSkeleton12 w2_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w2_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w2_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w2_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w2_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w2_5 28 (by decide +kernel))
private def w2_6 : List Int := [1,6,1,1,1,6,6,-1,-1,-1,-1,-1]
private theorem k2_6 : ClosedSkeleton12 w2_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w2_7 : List Int := [6,1,6,1,1,6,6,-1,-1,-1,-1,-1]
private theorem k2_7 : ClosedSkeleton12 w2_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w2_8 : List Int := [-6,-6,-6,1,6,6,6,-1,-1,-1,-1,-1]
private theorem k2_8 : ClosedSkeleton12 w2_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w2_9 : List Int := [6,6,6,1,6,6,6,-1,-1,-1,-1,-1]
private theorem k2_9 : ClosedSkeleton12 w2_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w2_10 : List Int := [1,-6,-1,6,6,6,6,-1,-1,-1,-1,-1]
private theorem k2_10 : ClosedSkeleton12 w2_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w2_11 : List Int := [1,-6,1,6,6,6,6,-1,-1,-1,-1,-1]
private theorem k2_11 : ClosedSkeleton12 w2_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket2 : List (List Int) := [w2_0,w2_1,w2_2,w2_3,w2_4,w2_5,w2_6,w2_7,w2_8,w2_9,w2_10,w2_11]
private theorem cov2 : dfaShardWords suffix2 6 = bucket2 := by decide +kernel
theorem close2 (v : List Int) (hv : v ∈ dfaShardWords suffix2 6) : ClosedSkeleton12 v := by
  rw [cov2] at hv
  simp only [bucket2,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k2_0
  · exact hv.symm ▸ k2_1
  · exact hv.symm ▸ k2_2
  · exact hv.symm ▸ k2_3
  · exact hv.symm ▸ k2_4
  · exact hv.symm ▸ k2_5
  · exact hv.symm ▸ k2_6
  · exact hv.symm ▸ k2_7
  · exact hv.symm ▸ k2_8
  · exact hv.symm ▸ k2_9
  · exact hv.symm ▸ k2_10
  · exact hv.symm ▸ k2_11
#print axioms close2
end AK3.Cost13.Batch
