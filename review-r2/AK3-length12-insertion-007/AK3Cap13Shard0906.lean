import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix906 : List Int := [-1,-6,-6,-1,6,6]
private def w906_0 : List Int := [-1,6,-1,-1,-1,-1,-1,-6,-6,-1,6,6]
private theorem k906_0 : ClosedSkeleton12 w906_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w906_1 : List Int := [-6,-6,-6,-1,6,-1,-1,-6,-6,-1,6,6]
private theorem k906_1 : ClosedSkeleton12 w906_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w906_2 : List Int := [6,6,6,-1,6,-1,-1,-6,-6,-1,6,6]
private theorem k906_2 : ClosedSkeleton12 w906_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w906_3 : List Int := [-1,-1,-6,-6,-1,-6,-1,-6,-6,-1,6,6]
private theorem k906_3 : ClosedSkeleton12 w906_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w906_4 : List Int := [1,-6,-6,1,1,-6,-1,-6,-6,-1,6,6]
private theorem k906_4 : ClosedSkeleton12 w906_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w906_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w906_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w906_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w906_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w906_4 28 (by decide +kernel))
private def w906_5 : List Int := [6,-1,-1,6,1,-6,-1,-6,-6,-1,6,6]
private theorem k906_5 : ClosedSkeleton12 w906_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w906_6 : List Int := [-6,1,-6,-1,-6,-6,-1,-6,-6,-1,6,6]
private theorem k906_6 : ClosedSkeleton12 w906_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w906_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w906_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w906_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w906_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w906_6 28 (by decide +kernel))
private def w906_7 : List Int := [6,1,-6,1,-6,-6,-1,-6,-6,-1,6,6]
private theorem k906_7 : ClosedSkeleton12 w906_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w906_8 : List Int := [-6,-1,-1,-6,-1,6,-1,-6,-6,-1,6,6]
private theorem k906_8 : ClosedSkeleton12 w906_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w906_9 : List Int := [6,-1,-1,-6,1,6,-1,-6,-6,-1,6,6]
private theorem k906_9 : ClosedSkeleton12 w906_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w906_10 : List Int := [1,6,1,1,6,6,-1,-6,-6,-1,6,6]
private theorem k906_10 : ClosedSkeleton12 w906_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w906_11 : List Int := [6,1,6,1,6,6,-1,-6,-6,-1,6,6]
private theorem k906_11 : ClosedSkeleton12 w906_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket906 : List (List Int) := [w906_0,w906_1,w906_2,w906_3,w906_4,w906_5,w906_6,w906_7,w906_8,w906_9,w906_10,w906_11]
private theorem cov906 : dfaShardWords suffix906 6 = bucket906 := by decide +kernel
theorem close906 (v : List Int) (hv : v ∈ dfaShardWords suffix906 6) : ClosedSkeleton12 v := by
  rw [cov906] at hv
  simp only [bucket906,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k906_0
  · exact hv.symm ▸ k906_1
  · exact hv.symm ▸ k906_2
  · exact hv.symm ▸ k906_3
  · exact hv.symm ▸ k906_4
  · exact hv.symm ▸ k906_5
  · exact hv.symm ▸ k906_6
  · exact hv.symm ▸ k906_7
  · exact hv.symm ▸ k906_8
  · exact hv.symm ▸ k906_9
  · exact hv.symm ▸ k906_10
  · exact hv.symm ▸ k906_11
#print axioms close906
end AK3.Cost13.Batch
