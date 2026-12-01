import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix507 : List Int := [1,1,6,-1,-1,-6]
private def w507_0 : List Int := [-6,1,-6,1,1,1,1,1,6,-1,-1,-6]
private theorem k507_0 : ClosedSkeleton12 w507_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w507_1 : List Int := [-6,-6,1,-6,1,1,1,1,6,-1,-1,-6]
private theorem k507_1 : ClosedSkeleton12 w507_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w507_2 : List Int := [1,1,6,-1,-6,1,1,1,6,-1,-1,-6]
private theorem k507_2 : ClosedSkeleton12 w507_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w507_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w507_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w507_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w507_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w507_2 28 (by decide +kernel))
private def w507_3 : List Int := [1,6,-1,-6,-6,1,1,1,6,-1,-1,-6]
private theorem k507_3 : ClosedSkeleton12 w507_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w507_4 : List Int := [-1,-1,6,-1,6,1,1,1,6,-1,-1,-6]
private theorem k507_4 : ClosedSkeleton12 w507_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w507_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w507_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w507_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w507_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w507_4 28 (by decide +kernel))
private def w507_5 : List Int := [-1,6,-1,6,6,1,1,1,6,-1,-1,-6]
private theorem k507_5 : ClosedSkeleton12 w507_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w507_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w507_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w507_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w507_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w507_5 28 (by decide +kernel))
private def w507_6 : List Int := [1,1,6,6,-1,-6,1,1,6,-1,-1,-6]
private theorem k507_6 : ClosedSkeleton12 w507_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w507_7 : List Int := [-1,6,6,1,1,-6,1,1,6,-1,-1,-6]
private theorem k507_7 : ClosedSkeleton12 w507_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w507_8 : List Int := [-6,-6,-6,-6,1,-6,1,1,6,-1,-1,-6]
private theorem k507_8 : ClosedSkeleton12 w507_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w507_9 : List Int := [-6,1,6,-1,-6,-6,1,1,6,-1,-1,-6]
private theorem k507_9 : ClosedSkeleton12 w507_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w507_10 : List Int := [-6,1,6,1,-6,-6,1,1,6,-1,-1,-6]
private theorem k507_10 : ClosedSkeleton12 w507_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w507_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w507_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w507_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w507_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w507_10 28 (by decide +kernel))
private def w507_11 : List Int := [-6,-1,-1,6,-1,6,1,1,6,-1,-1,-6]
private theorem k507_11 : ClosedSkeleton12 w507_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w507_12 : List Int := [-6,-1,-1,6,1,6,1,1,6,-1,-1,-6]
private theorem k507_12 : ClosedSkeleton12 w507_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w507_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w507_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w507_12 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w507_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w507_12 28 (by decide +kernel))
private def w507_13 : List Int := [-1,-6,1,1,6,6,1,1,6,-1,-1,-6]
private theorem k507_13 : ClosedSkeleton12 w507_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket507 : List (List Int) := [w507_0,w507_1,w507_2,w507_3,w507_4,w507_5,w507_6,w507_7,w507_8,w507_9,w507_10,w507_11,w507_12,w507_13]
private theorem cov507 : dfaShardWords suffix507 6 = bucket507 := by decide +kernel
theorem close507 (v : List Int) (hv : v ∈ dfaShardWords suffix507 6) : ClosedSkeleton12 v := by
  rw [cov507] at hv
  simp only [bucket507,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k507_0
  · exact hv.symm ▸ k507_1
  · exact hv.symm ▸ k507_2
  · exact hv.symm ▸ k507_3
  · exact hv.symm ▸ k507_4
  · exact hv.symm ▸ k507_5
  · exact hv.symm ▸ k507_6
  · exact hv.symm ▸ k507_7
  · exact hv.symm ▸ k507_8
  · exact hv.symm ▸ k507_9
  · exact hv.symm ▸ k507_10
  · exact hv.symm ▸ k507_11
  · exact hv.symm ▸ k507_12
  · exact hv.symm ▸ k507_13
#print axioms close507
end AK3.Cost13.Batch
