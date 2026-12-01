import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix393 : List Int := [-1,6,1,-6,-6,1]
private def w393_0 : List Int := [-1,-1,-6,-6,-1,-1,-1,6,1,-6,-6,1]
private theorem k393_0 : ClosedSkeleton12 w393_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w393_1 : List Int := [-6,1,-6,-1,-6,-1,-1,6,1,-6,-6,1]
private theorem k393_1 : ClosedSkeleton12 w393_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w393_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w393_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w393_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w393_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w393_1 28 (by decide +kernel))
private def w393_2 : List Int := [6,1,-6,1,-6,-1,-1,6,1,-6,-6,1]
private theorem k393_2 : ClosedSkeleton12 w393_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w393_3 : List Int := [-6,-1,-6,-1,6,-1,-1,6,1,-6,-6,1]
private theorem k393_3 : ClosedSkeleton12 w393_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w393_4 : List Int := [-1,6,1,1,6,-1,-1,6,1,-6,-6,1]
private theorem k393_4 : ClosedSkeleton12 w393_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w393_5 : List Int := [-1,6,-1,-6,-1,-6,-1,6,1,-6,-6,1]
private theorem k393_5 : ClosedSkeleton12 w393_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w393_6 : List Int := [1,6,-1,6,-1,-6,-1,6,1,-6,-6,1]
private theorem k393_6 : ClosedSkeleton12 w393_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w393_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w393_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w393_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w393_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w393_6 28 (by decide +kernel))
private def w393_7 : List Int := [-1,-6,-1,-6,1,-6,-1,6,1,-6,-6,1]
private theorem k393_7 : ClosedSkeleton12 w393_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w393_8 : List Int := [-6,1,6,6,1,-6,-1,6,1,-6,-6,1]
private theorem k393_8 : ClosedSkeleton12 w393_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w393_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w393_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w393_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w393_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w393_8 28 (by decide +kernel))
private def w393_9 : List Int := [-6,-6,-1,-1,-6,-6,-1,6,1,-6,-6,1]
private theorem k393_9 : ClosedSkeleton12 w393_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w393_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w393_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w393_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w393_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w393_9 28 (by decide +kernel))
private def w393_10 : List Int := [6,-1,-6,-6,-1,6,-1,6,1,-6,-6,1]
private theorem k393_10 : ClosedSkeleton12 w393_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w393_11 : List Int := [6,-1,6,6,-1,6,-1,6,1,-6,-6,1]
private theorem k393_11 : ClosedSkeleton12 w393_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w393_12 : List Int := [6,1,1,1,1,6,-1,6,1,-6,-6,1]
private theorem k393_12 : ClosedSkeleton12 w393_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w393_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w393_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w393_12 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w393_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w393_12 28 (by decide +kernel))
private def w393_13 : List Int := [-1,-6,1,-6,1,6,-1,6,1,-6,-6,1]
private theorem k393_13 : ClosedSkeleton12 w393_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket393 : List (List Int) := [w393_0,w393_1,w393_2,w393_3,w393_4,w393_5,w393_6,w393_7,w393_8,w393_9,w393_10,w393_11,w393_12,w393_13]
private theorem cov393 : dfaShardWords suffix393 6 = bucket393 := by decide +kernel
theorem close393 (v : List Int) (hv : v ∈ dfaShardWords suffix393 6) : ClosedSkeleton12 v := by
  rw [cov393] at hv
  simp only [bucket393,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k393_0
  · exact hv.symm ▸ k393_1
  · exact hv.symm ▸ k393_2
  · exact hv.symm ▸ k393_3
  · exact hv.symm ▸ k393_4
  · exact hv.symm ▸ k393_5
  · exact hv.symm ▸ k393_6
  · exact hv.symm ▸ k393_7
  · exact hv.symm ▸ k393_8
  · exact hv.symm ▸ k393_9
  · exact hv.symm ▸ k393_10
  · exact hv.symm ▸ k393_11
  · exact hv.symm ▸ k393_12
  · exact hv.symm ▸ k393_13
#print axioms close393
end AK3.Cost13.Batch
