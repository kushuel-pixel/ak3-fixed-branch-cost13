import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix138 : List Int := [-1,-6,-1,-6,-6,-1]
private def w138_0 : List Int := [-6,-1,-1,6,-1,-1,-1,-6,-1,-6,-6,-1]
private theorem k138_0 : ClosedSkeleton12 w138_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w138_1 : List Int := [6,1,-6,-1,-6,-1,-1,-6,-1,-6,-6,-1]
private theorem k138_1 : ClosedSkeleton12 w138_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w138_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w138_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w138_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w138_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w138_1 28 (by decide +kernel))
private def w138_2 : List Int := [6,6,1,-6,-6,-1,-1,-6,-1,-6,-6,-1]
private theorem k138_2 : ClosedSkeleton12 w138_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w138_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w138_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w138_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w138_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w138_2 28 (by decide +kernel))
private def w138_3 : List Int := [-1,-6,1,1,6,-1,-1,-6,-1,-6,-6,-1]
private theorem k138_3 : ClosedSkeleton12 w138_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w138_4 : List Int := [1,6,1,6,-1,-6,-1,-6,-1,-6,-6,-1]
private theorem k138_4 : ClosedSkeleton12 w138_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w138_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w138_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w138_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w138_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w138_4 28 (by decide +kernel))
private def w138_5 : List Int := [6,1,6,6,-1,-6,-1,-6,-1,-6,-6,-1]
private theorem k138_5 : ClosedSkeleton12 w138_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w138_6 : List Int := [-1,6,-1,-6,1,-6,-1,-6,-1,-6,-6,-1]
private theorem k138_6 : ClosedSkeleton12 w138_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w138_7 : List Int := [1,6,-1,6,1,-6,-1,-6,-1,-6,-6,-1]
private theorem k138_7 : ClosedSkeleton12 w138_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w138_8 : List Int := [6,6,-1,-1,-6,-6,-1,-6,-1,-6,-6,-1]
private theorem k138_8 : ClosedSkeleton12 w138_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w138_9 : List Int := [-1,6,6,-1,-6,-6,-1,-6,-1,-6,-6,-1]
private theorem k138_9 : ClosedSkeleton12 w138_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w138_10 : List Int := [-6,1,1,1,1,6,-1,-6,-1,-6,-6,-1]
private theorem k138_10 : ClosedSkeleton12 w138_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w138_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w138_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w138_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w138_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w138_10 28 (by decide +kernel))
private def w138_11 : List Int := [1,1,-6,1,1,6,-1,-6,-1,-6,-6,-1]
private theorem k138_11 : ClosedSkeleton12 w138_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w138_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w138_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w138_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w138_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w138_11 28 (by decide +kernel))
def bucket138 : List (List Int) := [w138_0,w138_1,w138_2,w138_3,w138_4,w138_5,w138_6,w138_7,w138_8,w138_9,w138_10,w138_11]
private theorem cov138 : dfaShardWords suffix138 6 = bucket138 := by decide +kernel
theorem close138 (v : List Int) (hv : v ∈ dfaShardWords suffix138 6) : ClosedSkeleton12 v := by
  rw [cov138] at hv
  simp only [bucket138,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k138_0
  · exact hv.symm ▸ k138_1
  · exact hv.symm ▸ k138_2
  · exact hv.symm ▸ k138_3
  · exact hv.symm ▸ k138_4
  · exact hv.symm ▸ k138_5
  · exact hv.symm ▸ k138_6
  · exact hv.symm ▸ k138_7
  · exact hv.symm ▸ k138_8
  · exact hv.symm ▸ k138_9
  · exact hv.symm ▸ k138_10
  · exact hv.symm ▸ k138_11
#print axioms close138
end AK3.Cost13.Batch
