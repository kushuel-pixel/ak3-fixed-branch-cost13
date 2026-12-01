import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix423 : List Int := [-1,-1,6,-1,6,1]
private def w423_0 : List Int := [6,-1,-1,6,-1,-1,-1,-1,6,-1,6,1]
private theorem k423_0 : ClosedSkeleton12 w423_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w423_1 : List Int := [1,-6,-1,-1,-6,-1,-1,-1,6,-1,6,1]
private theorem k423_1 : ClosedSkeleton12 w423_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w423_2 : List Int := [1,-6,1,1,-6,-1,-1,-1,6,-1,6,1]
private theorem k423_2 : ClosedSkeleton12 w423_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w423_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w423_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w423_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w423_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w423_2 28 (by decide +kernel))
private def w423_3 : List Int := [-6,-1,6,-1,6,-1,-1,-1,6,-1,6,1]
private theorem k423_3 : ClosedSkeleton12 w423_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w423_4 : List Int := [1,6,6,6,6,-1,-1,-1,6,-1,6,1]
private theorem k423_4 : ClosedSkeleton12 w423_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w423_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w423_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w423_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w423_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w423_4 28 (by decide +kernel))
private def w423_5 : List Int := [-1,-6,-1,-6,-1,-6,-1,-1,6,-1,6,1]
private theorem k423_5 : ClosedSkeleton12 w423_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w423_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w423_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w423_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w423_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w423_5 28 (by decide +kernel))
private def w423_6 : List Int := [-6,1,6,6,-1,-6,-1,-1,6,-1,6,1]
private theorem k423_6 : ClosedSkeleton12 w423_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w423_7 : List Int := [1,6,1,6,1,-6,-1,-1,6,-1,6,1]
private theorem k423_7 : ClosedSkeleton12 w423_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w423_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w423_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w423_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w423_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w423_7 28 (by decide +kernel))
private def w423_8 : List Int := [6,1,6,6,1,-6,-1,-1,6,-1,6,1]
private theorem k423_8 : ClosedSkeleton12 w423_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w423_9 : List Int := [-1,-6,-6,-1,-6,-6,-1,-1,6,-1,6,1]
private theorem k423_9 : ClosedSkeleton12 w423_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w423_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w423_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w423_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w423_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w423_9 28 (by decide +kernel))
private def w423_10 : List Int := [-6,-1,6,6,-1,6,-1,-1,6,-1,6,1]
private theorem k423_10 : ClosedSkeleton12 w423_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w423_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w423_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w423_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w423_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w423_10 28 (by decide +kernel))
private def w423_11 : List Int := [1,1,6,1,1,6,-1,-1,6,-1,6,1]
private theorem k423_11 : ClosedSkeleton12 w423_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w423_12 : List Int := [-1,6,1,-6,1,6,-1,-1,6,-1,6,1]
private theorem k423_12 : ClosedSkeleton12 w423_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w423_13 : List Int := [-1,6,1,6,1,6,-1,-1,6,-1,6,1]
private theorem k423_13 : ClosedSkeleton12 w423_13 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w423_13 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w423_13 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w423_13 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w423_13 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w423_13 28 (by decide +kernel))
def bucket423 : List (List Int) := [w423_0,w423_1,w423_2,w423_3,w423_4,w423_5,w423_6,w423_7,w423_8,w423_9,w423_10,w423_11,w423_12,w423_13]
private theorem cov423 : dfaShardWords suffix423 6 = bucket423 := by decide +kernel
theorem close423 (v : List Int) (hv : v ∈ dfaShardWords suffix423 6) : ClosedSkeleton12 v := by
  rw [cov423] at hv
  simp only [bucket423,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k423_0
  · exact hv.symm ▸ k423_1
  · exact hv.symm ▸ k423_2
  · exact hv.symm ▸ k423_3
  · exact hv.symm ▸ k423_4
  · exact hv.symm ▸ k423_5
  · exact hv.symm ▸ k423_6
  · exact hv.symm ▸ k423_7
  · exact hv.symm ▸ k423_8
  · exact hv.symm ▸ k423_9
  · exact hv.symm ▸ k423_10
  · exact hv.symm ▸ k423_11
  · exact hv.symm ▸ k423_12
  · exact hv.symm ▸ k423_13
#print axioms close423
end AK3.Cost13.Batch
