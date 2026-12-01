import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix1 : List Int := [-6,-1,-1,-1,-1,-1]
private def w1_0 : List Int := [-1,-1,6,-1,-1,-1,-6,-1,-1,-1,-1,-1]
private theorem k1_0 : ClosedSkeleton12 w1_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w1_1 : List Int := [-1,6,-1,6,-1,-1,-6,-1,-1,-1,-1,-1]
private theorem k1_1 : ClosedSkeleton12 w1_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w1_2 : List Int := [6,-1,-1,-6,-6,-1,-6,-1,-1,-1,-1,-1]
private theorem k1_2 : ClosedSkeleton12 w1_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w1_3 : List Int := [-6,-6,-1,-1,6,-1,-6,-1,-1,-1,-1,-1]
private theorem k1_3 : ClosedSkeleton12 w1_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w1_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w1_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w1_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w1_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w1_3 28 (by decide +kernel))
private def w1_4 : List Int := [-1,-1,6,1,1,1,-6,-1,-1,-1,-1,-1]
private theorem k1_4 : ClosedSkeleton12 w1_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w1_5 : List Int := [6,1,-6,-6,1,1,-6,-1,-1,-1,-1,-1]
private theorem k1_5 : ClosedSkeleton12 w1_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w1_6 : List Int := [-1,-6,-6,-1,6,1,-6,-1,-1,-1,-1,-1]
private theorem k1_6 : ClosedSkeleton12 w1_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w1_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w1_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w1_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w1_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w1_6 28 (by decide +kernel))
private def w1_7 : List Int := [1,-6,-1,-1,-1,-6,-6,-1,-1,-1,-1,-1]
private theorem k1_7 : ClosedSkeleton12 w1_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w1_8 : List Int := [1,-6,1,1,1,-6,-6,-1,-1,-1,-1,-1]
private theorem k1_8 : ClosedSkeleton12 w1_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w1_9 : List Int := [-6,-6,-6,1,-6,-6,-6,-1,-1,-1,-1,-1]
private theorem k1_9 : ClosedSkeleton12 w1_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w1_10 : List Int := [6,6,6,1,-6,-6,-6,-1,-1,-1,-1,-1]
private theorem k1_10 : ClosedSkeleton12 w1_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w1_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w1_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w1_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w1_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w1_10 28 (by decide +kernel))
def bucket1 : List (List Int) := [w1_0,w1_1,w1_2,w1_3,w1_4,w1_5,w1_6,w1_7,w1_8,w1_9,w1_10]
private theorem cov1 : dfaShardWords suffix1 6 = bucket1 := by decide +kernel
theorem close1 (v : List Int) (hv : v ∈ dfaShardWords suffix1 6) : ClosedSkeleton12 v := by
  rw [cov1] at hv
  simp only [bucket1,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k1_0
  · exact hv.symm ▸ k1_1
  · exact hv.symm ▸ k1_2
  · exact hv.symm ▸ k1_3
  · exact hv.symm ▸ k1_4
  · exact hv.symm ▸ k1_5
  · exact hv.symm ▸ k1_6
  · exact hv.symm ▸ k1_7
  · exact hv.symm ▸ k1_8
  · exact hv.symm ▸ k1_9
  · exact hv.symm ▸ k1_10
#print axioms close1
end AK3.Cost13.Batch
