import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix549 : List Int := [1,1,1,6,-1,-6]
private def w549_0 : List Int := [1,6,-1,-6,1,1,1,1,1,6,-1,-6]
private theorem k549_0 : ClosedSkeleton12 w549_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w549_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w549_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w549_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w549_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w549_0 28 (by decide +kernel))
private def w549_1 : List Int := [6,6,1,1,-6,1,1,1,1,6,-1,-6]
private theorem k549_1 : ClosedSkeleton12 w549_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w549_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w549_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w549_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w549_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w549_1 28 (by decide +kernel))
private def w549_2 : List Int := [-1,-1,-1,-1,6,1,1,1,1,6,-1,-6]
private theorem k549_2 : ClosedSkeleton12 w549_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w549_3 : List Int := [-6,1,1,6,6,1,1,1,1,6,-1,-6]
private theorem k549_3 : ClosedSkeleton12 w549_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w549_4 : List Int := [-6,-1,-6,-1,-1,-6,1,1,1,6,-1,-6]
private theorem k549_4 : ClosedSkeleton12 w549_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w549_5 : List Int := [6,6,-1,-6,1,-6,1,1,1,6,-1,-6]
private theorem k549_5 : ClosedSkeleton12 w549_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w549_6 : List Int := [1,1,6,1,-6,-6,1,1,1,6,-1,-6]
private theorem k549_6 : ClosedSkeleton12 w549_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w549_7 : List Int := [-1,6,1,-6,-6,-6,1,1,1,6,-1,-6]
private theorem k549_7 : ClosedSkeleton12 w549_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w549_8 : List Int := [-6,-1,-6,-1,-1,6,1,1,1,6,-1,-6]
private theorem k549_8 : ClosedSkeleton12 w549_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w549_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w549_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w549_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w549_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w549_8 28 (by decide +kernel))
private def w549_9 : List Int := [6,6,-1,-6,1,6,1,1,1,6,-1,-6]
private theorem k549_9 : ClosedSkeleton12 w549_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w549_10 : List Int := [1,1,6,1,6,6,1,1,1,6,-1,-6]
private theorem k549_10 : ClosedSkeleton12 w549_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w549_11 : List Int := [-1,6,1,6,6,6,1,1,1,6,-1,-6]
private theorem k549_11 : ClosedSkeleton12 w549_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket549 : List (List Int) := [w549_0,w549_1,w549_2,w549_3,w549_4,w549_5,w549_6,w549_7,w549_8,w549_9,w549_10,w549_11]
private theorem cov549 : dfaShardWords suffix549 6 = bucket549 := by decide +kernel
theorem close549 (v : List Int) (hv : v ∈ dfaShardWords suffix549 6) : ClosedSkeleton12 v := by
  rw [cov549] at hv
  simp only [bucket549,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k549_0
  · exact hv.symm ▸ k549_1
  · exact hv.symm ▸ k549_2
  · exact hv.symm ▸ k549_3
  · exact hv.symm ▸ k549_4
  · exact hv.symm ▸ k549_5
  · exact hv.symm ▸ k549_6
  · exact hv.symm ▸ k549_7
  · exact hv.symm ▸ k549_8
  · exact hv.symm ▸ k549_9
  · exact hv.symm ▸ k549_10
  · exact hv.symm ▸ k549_11
#print axioms close549
end AK3.Cost13.Batch
