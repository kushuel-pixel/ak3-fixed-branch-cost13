import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix775 : List Int := [-6,-1,-6,-6,-1,6]
private def w775_0 : List Int := [6,1,6,-1,-1,-1,-6,-1,-6,-6,-1,6]
private theorem k775_0 : ClosedSkeleton12 w775_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w775_1 : List Int := [-1,6,-1,-6,-6,-1,-6,-1,-6,-6,-1,6]
private theorem k775_1 : ClosedSkeleton12 w775_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w775_2 : List Int := [1,1,6,-1,6,-1,-6,-1,-6,-6,-1,6]
private theorem k775_2 : ClosedSkeleton12 w775_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w775_3 : List Int := [1,6,1,1,1,1,-6,-1,-6,-6,-1,6]
private theorem k775_3 : ClosedSkeleton12 w775_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w775_4 : List Int := [6,1,6,1,1,1,-6,-1,-6,-6,-1,6]
private theorem k775_4 : ClosedSkeleton12 w775_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w775_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w775_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w775_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w775_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w775_4 28 (by decide +kernel))
private def w775_5 : List Int := [-1,-1,-6,-1,-6,1,-6,-1,-6,-6,-1,6]
private theorem k775_5 : ClosedSkeleton12 w775_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w775_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w775_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w775_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w775_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w775_5 28 (by decide +kernel))
private def w775_6 : List Int := [-1,-1,-6,1,-6,1,-6,-1,-6,-6,-1,6]
private theorem k775_6 : ClosedSkeleton12 w775_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w775_7 : List Int := [-6,-6,-6,1,6,1,-6,-1,-6,-6,-1,6]
private theorem k775_7 : ClosedSkeleton12 w775_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w775_8 : List Int := [6,6,6,1,6,1,-6,-1,-6,-6,-1,6]
private theorem k775_8 : ClosedSkeleton12 w775_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w775_9 : List Int := [1,-6,-1,6,6,1,-6,-1,-6,-6,-1,6]
private theorem k775_9 : ClosedSkeleton12 w775_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w775_10 : List Int := [1,-6,1,6,6,1,-6,-1,-6,-6,-1,6]
private theorem k775_10 : ClosedSkeleton12 w775_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w775_11 : List Int := [-6,-1,-1,-6,1,-6,-6,-1,-6,-6,-1,6]
private theorem k775_11 : ClosedSkeleton12 w775_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w775_12 : List Int := [6,-1,-6,-1,-6,-6,-6,-1,-6,-6,-1,6]
private theorem k775_12 : ClosedSkeleton12 w775_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w775_13 : List Int := [6,-1,6,-1,-6,-6,-6,-1,-6,-6,-1,6]
private theorem k775_13 : ClosedSkeleton12 w775_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket775 : List (List Int) := [w775_0,w775_1,w775_2,w775_3,w775_4,w775_5,w775_6,w775_7,w775_8,w775_9,w775_10,w775_11,w775_12,w775_13]
private theorem cov775 : dfaShardWords suffix775 6 = bucket775 := by decide +kernel
theorem close775 (v : List Int) (hv : v ∈ dfaShardWords suffix775 6) : ClosedSkeleton12 v := by
  rw [cov775] at hv
  simp only [bucket775,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k775_0
  · exact hv.symm ▸ k775_1
  · exact hv.symm ▸ k775_2
  · exact hv.symm ▸ k775_3
  · exact hv.symm ▸ k775_4
  · exact hv.symm ▸ k775_5
  · exact hv.symm ▸ k775_6
  · exact hv.symm ▸ k775_7
  · exact hv.symm ▸ k775_8
  · exact hv.symm ▸ k775_9
  · exact hv.symm ▸ k775_10
  · exact hv.symm ▸ k775_11
  · exact hv.symm ▸ k775_12
  · exact hv.symm ▸ k775_13
#print axioms close775
end AK3.Cost13.Batch
