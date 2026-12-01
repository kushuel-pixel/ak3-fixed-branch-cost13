import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix848 : List Int := [6,1,1,-6,1,6]
private def w848_0 : List Int := [-6,-6,-6,-6,-1,-1,6,1,1,-6,1,6]
private theorem k848_0 : ClosedSkeleton12 w848_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w848_1 : List Int := [-1,-6,-6,-6,-6,-1,6,1,1,-6,1,6]
private theorem k848_1 : ClosedSkeleton12 w848_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w848_2 : List Int := [6,6,1,1,1,1,6,1,1,-6,1,6]
private theorem k848_2 : ClosedSkeleton12 w848_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w848_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w848_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w848_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w848_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w848_2 28 (by decide +kernel))
private def w848_3 : List Int := [1,1,6,6,1,1,6,1,1,-6,1,6]
private theorem k848_3 : ClosedSkeleton12 w848_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w848_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w848_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w848_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w848_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w848_3 28 (by decide +kernel))
private def w848_4 : List Int := [-6,-1,6,1,-6,1,6,1,1,-6,1,6]
private theorem k848_4 : ClosedSkeleton12 w848_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w848_5 : List Int := [6,-1,-6,1,6,1,6,1,1,-6,1,6]
private theorem k848_5 : ClosedSkeleton12 w848_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w848_6 : List Int := [6,-1,6,1,6,1,6,1,1,-6,1,6]
private theorem k848_6 : ClosedSkeleton12 w848_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w848_7 : List Int := [-1,-1,-1,6,6,1,6,1,1,-6,1,6]
private theorem k848_7 : ClosedSkeleton12 w848_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w848_8 : List Int := [1,1,1,6,6,1,6,1,1,-6,1,6]
private theorem k848_8 : ClosedSkeleton12 w848_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w848_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w848_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w848_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w848_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w848_8 28 (by decide +kernel))
private def w848_9 : List Int := [1,6,1,6,-1,6,6,1,1,-6,1,6]
private theorem k848_9 : ClosedSkeleton12 w848_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w848_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w848_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w848_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w848_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w848_9 28 (by decide +kernel))
private def w848_10 : List Int := [6,1,6,6,-1,6,6,1,1,-6,1,6]
private theorem k848_10 : ClosedSkeleton12 w848_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w848_11 : List Int := [-1,6,-1,-6,1,6,6,1,1,-6,1,6]
private theorem k848_11 : ClosedSkeleton12 w848_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w848_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w848_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w848_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w848_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w848_11 28 (by decide +kernel))
private def w848_12 : List Int := [1,6,-1,6,1,6,6,1,1,-6,1,6]
private theorem k848_12 : ClosedSkeleton12 w848_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w848_13 : List Int := [-6,-1,-1,6,6,6,6,1,1,-6,1,6]
private theorem k848_13 : ClosedSkeleton12 w848_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket848 : List (List Int) := [w848_0,w848_1,w848_2,w848_3,w848_4,w848_5,w848_6,w848_7,w848_8,w848_9,w848_10,w848_11,w848_12,w848_13]
private theorem cov848 : dfaShardWords suffix848 6 = bucket848 := by decide +kernel
theorem close848 (v : List Int) (hv : v ∈ dfaShardWords suffix848 6) : ClosedSkeleton12 v := by
  rw [cov848] at hv
  simp only [bucket848,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k848_0
  · exact hv.symm ▸ k848_1
  · exact hv.symm ▸ k848_2
  · exact hv.symm ▸ k848_3
  · exact hv.symm ▸ k848_4
  · exact hv.symm ▸ k848_5
  · exact hv.symm ▸ k848_6
  · exact hv.symm ▸ k848_7
  · exact hv.symm ▸ k848_8
  · exact hv.symm ▸ k848_9
  · exact hv.symm ▸ k848_10
  · exact hv.symm ▸ k848_11
  · exact hv.symm ▸ k848_12
  · exact hv.symm ▸ k848_13
#print axioms close848
end AK3.Cost13.Batch
