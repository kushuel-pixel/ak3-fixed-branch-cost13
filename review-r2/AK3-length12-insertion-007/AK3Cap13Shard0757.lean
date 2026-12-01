import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix757 : List Int := [-6,-1,-1,-6,-1,6]
private def w757_0 : List Int := [-1,-6,-6,-1,-1,-1,-6,-1,-1,-6,-1,6]
private theorem k757_0 : ClosedSkeleton12 w757_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w757_1 : List Int := [-1,6,-1,-1,-6,-1,-6,-1,-1,-6,-1,6]
private theorem k757_1 : ClosedSkeleton12 w757_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w757_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w757_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w757_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w757_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w757_1 28 (by decide +kernel))
private def w757_2 : List Int := [-6,-1,-6,1,-6,-1,-6,-1,-1,-6,-1,6]
private theorem k757_2 : ClosedSkeleton12 w757_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w757_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w757_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w757_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w757_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w757_2 28 (by decide +kernel))
private def w757_3 : List Int := [-1,6,-1,-1,6,-1,-6,-1,-1,-6,-1,6]
private theorem k757_3 : ClosedSkeleton12 w757_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w757_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w757_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w757_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w757_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w757_3 28 (by decide +kernel))
private def w757_4 : List Int := [-6,-1,-6,1,6,-1,-6,-1,-1,-6,-1,6]
private theorem k757_4 : ClosedSkeleton12 w757_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w757_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w757_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w757_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w757_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w757_4 28 (by decide +kernel))
private def w757_5 : List Int := [-1,-6,-6,1,1,1,-6,-1,-1,-6,-1,6]
private theorem k757_5 : ClosedSkeleton12 w757_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w757_6 : List Int := [1,6,1,1,-6,1,-6,-1,-1,-6,-1,6]
private theorem k757_6 : ClosedSkeleton12 w757_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w757_7 : List Int := [6,1,6,1,-6,1,-6,-1,-1,-6,-1,6]
private theorem k757_7 : ClosedSkeleton12 w757_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w757_8 : List Int := [-6,1,-6,-1,6,1,-6,-1,-1,-6,-1,6]
private theorem k757_8 : ClosedSkeleton12 w757_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w757_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w757_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w757_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w757_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w757_8 28 (by decide +kernel))
private def w757_9 : List Int := [6,1,-6,1,6,1,-6,-1,-1,-6,-1,6]
private theorem k757_9 : ClosedSkeleton12 w757_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w757_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w757_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w757_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w757_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w757_9 28 (by decide +kernel))
private def w757_10 : List Int := [-6,-1,-1,-1,-1,-6,-6,-1,-1,-6,-1,6]
private theorem k757_10 : ClosedSkeleton12 w757_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w757_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w757_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w757_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w757_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w757_10 28 (by decide +kernel))
private def w757_11 : List Int := [-1,-1,-1,-1,-6,-6,-6,-1,-1,-6,-1,6]
private theorem k757_11 : ClosedSkeleton12 w757_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket757 : List (List Int) := [w757_0,w757_1,w757_2,w757_3,w757_4,w757_5,w757_6,w757_7,w757_8,w757_9,w757_10,w757_11]
private theorem cov757 : dfaShardWords suffix757 6 = bucket757 := by decide +kernel
theorem close757 (v : List Int) (hv : v ∈ dfaShardWords suffix757 6) : ClosedSkeleton12 v := by
  rw [cov757] at hv
  simp only [bucket757,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k757_0
  · exact hv.symm ▸ k757_1
  · exact hv.symm ▸ k757_2
  · exact hv.symm ▸ k757_3
  · exact hv.symm ▸ k757_4
  · exact hv.symm ▸ k757_5
  · exact hv.symm ▸ k757_6
  · exact hv.symm ▸ k757_7
  · exact hv.symm ▸ k757_8
  · exact hv.symm ▸ k757_9
  · exact hv.symm ▸ k757_10
  · exact hv.symm ▸ k757_11
#print axioms close757
end AK3.Cost13.Batch
