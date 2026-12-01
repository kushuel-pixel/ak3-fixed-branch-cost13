import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix858 : List Int := [1,1,-6,-6,1,6]
private def w858_0 : List Int := [-1,-6,1,1,-6,1,1,1,-6,-6,1,6]
private theorem k858_0 : ClosedSkeleton12 w858_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w858_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w858_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w858_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w858_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w858_0 28 (by decide +kernel))
private def w858_1 : List Int := [-6,1,6,-1,6,1,1,1,-6,-6,1,6]
private theorem k858_1 : ClosedSkeleton12 w858_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w858_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w858_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w858_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w858_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w858_1 28 (by decide +kernel))
private def w858_2 : List Int := [-6,1,6,1,6,1,1,1,-6,-6,1,6]
private theorem k858_2 : ClosedSkeleton12 w858_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w858_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w858_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w858_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w858_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w858_2 28 (by decide +kernel))
private def w858_3 : List Int := [6,6,1,6,6,1,1,1,-6,-6,1,6]
private theorem k858_3 : ClosedSkeleton12 w858_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w858_4 : List Int := [6,-1,-6,-6,-1,-6,1,1,-6,-6,1,6]
private theorem k858_4 : ClosedSkeleton12 w858_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w858_5 : List Int := [6,-1,6,6,-1,-6,1,1,-6,-6,1,6]
private theorem k858_5 : ClosedSkeleton12 w858_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w858_6 : List Int := [6,1,1,1,1,-6,1,1,-6,-6,1,6]
private theorem k858_6 : ClosedSkeleton12 w858_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w858_7 : List Int := [-1,-6,1,-6,1,-6,1,1,-6,-6,1,6]
private theorem k858_7 : ClosedSkeleton12 w858_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w858_8 : List Int := [1,-6,-6,1,-6,-6,1,1,-6,-6,1,6]
private theorem k858_8 : ClosedSkeleton12 w858_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w858_9 : List Int := [-1,-1,6,-1,-1,6,1,1,-6,-6,1,6]
private theorem k858_9 : ClosedSkeleton12 w858_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w858_10 : List Int := [-1,6,-1,6,-1,6,1,1,-6,-6,1,6]
private theorem k858_10 : ClosedSkeleton12 w858_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w858_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w858_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w858_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w858_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w858_10 28 (by decide +kernel))
private def w858_11 : List Int := [1,-6,-1,-6,1,6,1,1,-6,-6,1,6]
private theorem k858_11 : ClosedSkeleton12 w858_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w858_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w858_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w858_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w858_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w858_11 28 (by decide +kernel))
private def w858_12 : List Int := [1,-6,1,-6,1,6,1,1,-6,-6,1,6]
private theorem k858_12 : ClosedSkeleton12 w858_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w858_13 : List Int := [-6,-6,-1,-1,6,6,1,1,-6,-6,1,6]
private theorem k858_13 : ClosedSkeleton12 w858_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket858 : List (List Int) := [w858_0,w858_1,w858_2,w858_3,w858_4,w858_5,w858_6,w858_7,w858_8,w858_9,w858_10,w858_11,w858_12,w858_13]
private theorem cov858 : dfaShardWords suffix858 6 = bucket858 := by decide +kernel
theorem close858 (v : List Int) (hv : v ∈ dfaShardWords suffix858 6) : ClosedSkeleton12 v := by
  rw [cov858] at hv
  simp only [bucket858,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k858_0
  · exact hv.symm ▸ k858_1
  · exact hv.symm ▸ k858_2
  · exact hv.symm ▸ k858_3
  · exact hv.symm ▸ k858_4
  · exact hv.symm ▸ k858_5
  · exact hv.symm ▸ k858_6
  · exact hv.symm ▸ k858_7
  · exact hv.symm ▸ k858_8
  · exact hv.symm ▸ k858_9
  · exact hv.symm ▸ k858_10
  · exact hv.symm ▸ k858_11
  · exact hv.symm ▸ k858_12
  · exact hv.symm ▸ k858_13
#print axioms close858
end AK3.Cost13.Batch
