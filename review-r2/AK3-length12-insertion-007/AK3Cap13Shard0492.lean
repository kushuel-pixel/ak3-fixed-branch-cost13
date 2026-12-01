import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix492 : List Int := [-1,6,-1,-1,-1,-6]
private def w492_0 : List Int := [-6,-6,-6,-1,-1,-1,-1,6,-1,-1,-1,-6]
private theorem k492_0 : ClosedSkeleton12 w492_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w492_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w492_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w492_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w492_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w492_0 28 (by decide +kernel))
private def w492_1 : List Int := [6,6,6,-1,-1,-1,-1,6,-1,-1,-1,-6]
private theorem k492_1 : ClosedSkeleton12 w492_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w492_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w492_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w492_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w492_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w492_1 28 (by decide +kernel))
private def w492_2 : List Int := [-6,-1,-6,-6,-1,-1,-1,6,-1,-1,-1,-6]
private theorem k492_2 : ClosedSkeleton12 w492_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w492_3 : List Int := [-1,-1,-6,-6,-6,-1,-1,6,-1,-1,-1,-6]
private theorem k492_3 : ClosedSkeleton12 w492_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w492_4 : List Int := [1,6,6,-1,6,-1,-1,6,-1,-1,-1,-6]
private theorem k492_4 : ClosedSkeleton12 w492_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w492_5 : List Int := [1,6,6,1,6,-1,-1,6,-1,-1,-1,-6]
private theorem k492_5 : ClosedSkeleton12 w492_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w492_6 : List Int := [-1,-1,6,6,6,-1,-1,6,-1,-1,-1,-6]
private theorem k492_6 : ClosedSkeleton12 w492_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w492_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w492_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w492_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w492_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w492_6 28 (by decide +kernel))
private def w492_7 : List Int := [6,-1,-6,-1,-1,-6,-1,6,-1,-1,-1,-6]
private theorem k492_7 : ClosedSkeleton12 w492_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w492_8 : List Int := [6,-1,6,-1,-1,-6,-1,6,-1,-1,-1,-6]
private theorem k492_8 : ClosedSkeleton12 w492_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w492_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w492_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w492_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w492_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w492_8 28 (by decide +kernel))
private def w492_9 : List Int := [-6,-6,-1,-6,1,-6,-1,6,-1,-1,-1,-6]
private theorem k492_9 : ClosedSkeleton12 w492_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w492_10 : List Int := [-6,-6,-1,6,1,-6,-1,6,-1,-1,-1,-6]
private theorem k492_10 : ClosedSkeleton12 w492_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w492_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w492_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w492_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w492_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w492_10 28 (by decide +kernel))
private def w492_11 : List Int := [-6,-1,-1,-1,-6,-6,-1,6,-1,-1,-1,-6]
private theorem k492_11 : ClosedSkeleton12 w492_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w492_12 : List Int := [-6,1,1,1,-6,-6,-1,6,-1,-1,-1,-6]
private theorem k492_12 : ClosedSkeleton12 w492_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w492_13 : List Int := [1,1,-6,1,-6,-6,-1,6,-1,-1,-1,-6]
private theorem k492_13 : ClosedSkeleton12 w492_13 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w492_13 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w492_13 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w492_13 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w492_13 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w492_13 28 (by decide +kernel))
private def w492_14 : List Int := [6,-1,-1,-1,6,6,-1,6,-1,-1,-1,-6]
private theorem k492_14 : ClosedSkeleton12 w492_14 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w492_14 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w492_14 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w492_14 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w492_14 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w492_14 28 (by decide +kernel))
private def w492_15 : List Int := [6,1,1,1,6,6,-1,6,-1,-1,-1,-6]
private theorem k492_15 : ClosedSkeleton12 w492_15 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket492 : List (List Int) := [w492_0,w492_1,w492_2,w492_3,w492_4,w492_5,w492_6,w492_7,w492_8,w492_9,w492_10,w492_11,w492_12,w492_13,w492_14,w492_15]
private theorem cov492 : dfaShardWords suffix492 6 = bucket492 := by decide +kernel
theorem close492 (v : List Int) (hv : v ∈ dfaShardWords suffix492 6) : ClosedSkeleton12 v := by
  rw [cov492] at hv
  simp only [bucket492,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k492_0
  · exact hv.symm ▸ k492_1
  · exact hv.symm ▸ k492_2
  · exact hv.symm ▸ k492_3
  · exact hv.symm ▸ k492_4
  · exact hv.symm ▸ k492_5
  · exact hv.symm ▸ k492_6
  · exact hv.symm ▸ k492_7
  · exact hv.symm ▸ k492_8
  · exact hv.symm ▸ k492_9
  · exact hv.symm ▸ k492_10
  · exact hv.symm ▸ k492_11
  · exact hv.symm ▸ k492_12
  · exact hv.symm ▸ k492_13
  · exact hv.symm ▸ k492_14
  · exact hv.symm ▸ k492_15
#print axioms close492
end AK3.Cost13.Batch
