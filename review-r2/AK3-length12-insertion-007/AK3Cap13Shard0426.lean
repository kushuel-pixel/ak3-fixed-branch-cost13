import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix426 : List Int := [1,1,6,-1,6,1]
private def w426_0 : List Int := [1,-6,-1,-1,-6,1,1,1,6,-1,6,1]
private theorem k426_0 : ClosedSkeleton12 w426_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w426_1 : List Int := [1,-6,1,1,-6,1,1,1,6,-1,6,1]
private theorem k426_1 : ClosedSkeleton12 w426_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w426_2 : List Int := [-6,-1,6,-1,6,1,1,1,6,-1,6,1]
private theorem k426_2 : ClosedSkeleton12 w426_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w426_3 : List Int := [1,6,6,6,6,1,1,1,6,-1,6,1]
private theorem k426_3 : ClosedSkeleton12 w426_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w426_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w426_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w426_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w426_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w426_3 28 (by decide +kernel))
private def w426_4 : List Int := [-1,6,-1,-6,-1,-6,1,1,6,-1,6,1]
private theorem k426_4 : ClosedSkeleton12 w426_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w426_5 : List Int := [1,6,-1,6,-1,-6,1,1,6,-1,6,1]
private theorem k426_5 : ClosedSkeleton12 w426_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w426_6 : List Int := [-1,-6,-1,-6,1,-6,1,1,6,-1,6,1]
private theorem k426_6 : ClosedSkeleton12 w426_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w426_7 : List Int := [-6,1,6,6,1,-6,1,1,6,-1,6,1]
private theorem k426_7 : ClosedSkeleton12 w426_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w426_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w426_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w426_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w426_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w426_7 28 (by decide +kernel))
private def w426_8 : List Int := [-6,-6,-1,-1,-6,-6,1,1,6,-1,6,1]
private theorem k426_8 : ClosedSkeleton12 w426_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w426_9 : List Int := [6,-1,-6,-6,-1,6,1,1,6,-1,6,1]
private theorem k426_9 : ClosedSkeleton12 w426_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w426_10 : List Int := [6,-1,6,6,-1,6,1,1,6,-1,6,1]
private theorem k426_10 : ClosedSkeleton12 w426_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w426_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w426_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w426_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w426_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w426_10 28 (by decide +kernel))
private def w426_11 : List Int := [6,1,1,1,1,6,1,1,6,-1,6,1]
private theorem k426_11 : ClosedSkeleton12 w426_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w426_12 : List Int := [-1,-6,1,-6,1,6,1,1,6,-1,6,1]
private theorem k426_12 : ClosedSkeleton12 w426_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket426 : List (List Int) := [w426_0,w426_1,w426_2,w426_3,w426_4,w426_5,w426_6,w426_7,w426_8,w426_9,w426_10,w426_11,w426_12]
private theorem cov426 : dfaShardWords suffix426 6 = bucket426 := by decide +kernel
theorem close426 (v : List Int) (hv : v ∈ dfaShardWords suffix426 6) : ClosedSkeleton12 v := by
  rw [cov426] at hv
  simp only [bucket426,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k426_0
  · exact hv.symm ▸ k426_1
  · exact hv.symm ▸ k426_2
  · exact hv.symm ▸ k426_3
  · exact hv.symm ▸ k426_4
  · exact hv.symm ▸ k426_5
  · exact hv.symm ▸ k426_6
  · exact hv.symm ▸ k426_7
  · exact hv.symm ▸ k426_8
  · exact hv.symm ▸ k426_9
  · exact hv.symm ▸ k426_10
  · exact hv.symm ▸ k426_11
  · exact hv.symm ▸ k426_12
#print axioms close426
end AK3.Cost13.Batch
