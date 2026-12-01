import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix689 : List Int := [6,1,-6,1,-6,-6]
private def w689_0 : List Int := [-6,-6,-6,-6,-1,-1,6,1,-6,1,-6,-6]
private theorem k689_0 : ClosedSkeleton12 w689_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w689_1 : List Int := [-1,-6,-6,-6,-6,-1,6,1,-6,1,-6,-6]
private theorem k689_1 : ClosedSkeleton12 w689_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w689_2 : List Int := [6,6,1,1,1,1,6,1,-6,1,-6,-6]
private theorem k689_2 : ClosedSkeleton12 w689_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w689_3 : List Int := [1,1,6,6,1,1,6,1,-6,1,-6,-6]
private theorem k689_3 : ClosedSkeleton12 w689_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w689_4 : List Int := [-6,-1,6,1,-6,1,6,1,-6,1,-6,-6]
private theorem k689_4 : ClosedSkeleton12 w689_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w689_5 : List Int := [6,-1,-6,1,6,1,6,1,-6,1,-6,-6]
private theorem k689_5 : ClosedSkeleton12 w689_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w689_6 : List Int := [6,-1,6,1,6,1,6,1,-6,1,-6,-6]
private theorem k689_6 : ClosedSkeleton12 w689_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w689_7 : List Int := [-1,-1,-1,6,6,1,6,1,-6,1,-6,-6]
private theorem k689_7 : ClosedSkeleton12 w689_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w689_8 : List Int := [1,1,1,6,6,1,6,1,-6,1,-6,-6]
private theorem k689_8 : ClosedSkeleton12 w689_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w689_9 : List Int := [1,6,1,6,-1,6,6,1,-6,1,-6,-6]
private theorem k689_9 : ClosedSkeleton12 w689_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w689_10 : List Int := [6,1,6,6,-1,6,6,1,-6,1,-6,-6]
private theorem k689_10 : ClosedSkeleton12 w689_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w689_11 : List Int := [-1,6,-1,-6,1,6,6,1,-6,1,-6,-6]
private theorem k689_11 : ClosedSkeleton12 w689_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w689_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w689_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w689_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w689_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w689_11 28 (by decide +kernel))
private def w689_12 : List Int := [1,6,-1,6,1,6,6,1,-6,1,-6,-6]
private theorem k689_12 : ClosedSkeleton12 w689_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w689_13 : List Int := [-6,-1,-1,6,6,6,6,1,-6,1,-6,-6]
private theorem k689_13 : ClosedSkeleton12 w689_13 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w689_13 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w689_13 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w689_13 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w689_13 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w689_13 28 (by decide +kernel))
def bucket689 : List (List Int) := [w689_0,w689_1,w689_2,w689_3,w689_4,w689_5,w689_6,w689_7,w689_8,w689_9,w689_10,w689_11,w689_12,w689_13]
private theorem cov689 : dfaShardWords suffix689 6 = bucket689 := by decide +kernel
theorem close689 (v : List Int) (hv : v ∈ dfaShardWords suffix689 6) : ClosedSkeleton12 v := by
  rw [cov689] at hv
  simp only [bucket689,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k689_0
  · exact hv.symm ▸ k689_1
  · exact hv.symm ▸ k689_2
  · exact hv.symm ▸ k689_3
  · exact hv.symm ▸ k689_4
  · exact hv.symm ▸ k689_5
  · exact hv.symm ▸ k689_6
  · exact hv.symm ▸ k689_7
  · exact hv.symm ▸ k689_8
  · exact hv.symm ▸ k689_9
  · exact hv.symm ▸ k689_10
  · exact hv.symm ▸ k689_11
  · exact hv.symm ▸ k689_12
  · exact hv.symm ▸ k689_13
#print axioms close689
end AK3.Cost13.Batch
