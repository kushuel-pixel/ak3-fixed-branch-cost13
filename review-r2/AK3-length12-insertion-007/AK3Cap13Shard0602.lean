import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix602 : List Int := [6,6,-1,-6,1,-6]
private def w602_0 : List Int := [-1,-1,-6,-1,-1,-1,6,6,-1,-6,1,-6]
private theorem k602_0 : ClosedSkeleton12 w602_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w602_1 : List Int := [1,1,1,1,-6,-1,6,6,-1,-6,1,-6]
private theorem k602_1 : ClosedSkeleton12 w602_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w602_2 : List Int := [-1,-1,-6,1,1,1,6,6,-1,-6,1,-6]
private theorem k602_2 : ClosedSkeleton12 w602_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w602_3 : List Int := [1,1,1,1,-6,1,6,6,-1,-6,1,-6]
private theorem k602_3 : ClosedSkeleton12 w602_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w602_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w602_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w602_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w602_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w602_3 28 (by decide +kernel))
private def w602_4 : List Int := [1,6,-1,-1,-1,6,6,6,-1,-6,1,-6]
private theorem k602_4 : ClosedSkeleton12 w602_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w602_5 : List Int := [-6,-6,1,6,-1,6,6,6,-1,-6,1,-6]
private theorem k602_5 : ClosedSkeleton12 w602_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w602_6 : List Int := [1,6,1,1,1,6,6,6,-1,-6,1,-6]
private theorem k602_6 : ClosedSkeleton12 w602_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w602_7 : List Int := [6,1,6,1,1,6,6,6,-1,-6,1,-6]
private theorem k602_7 : ClosedSkeleton12 w602_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w602_8 : List Int := [-6,-6,-6,1,6,6,6,6,-1,-6,1,-6]
private theorem k602_8 : ClosedSkeleton12 w602_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w602_9 : List Int := [6,6,6,1,6,6,6,6,-1,-6,1,-6]
private theorem k602_9 : ClosedSkeleton12 w602_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w602_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w602_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w602_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w602_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w602_9 28 (by decide +kernel))
private def w602_10 : List Int := [1,-6,-1,6,6,6,6,6,-1,-6,1,-6]
private theorem k602_10 : ClosedSkeleton12 w602_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w602_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w602_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w602_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w602_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w602_10 28 (by decide +kernel))
private def w602_11 : List Int := [1,-6,1,6,6,6,6,6,-1,-6,1,-6]
private theorem k602_11 : ClosedSkeleton12 w602_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket602 : List (List Int) := [w602_0,w602_1,w602_2,w602_3,w602_4,w602_5,w602_6,w602_7,w602_8,w602_9,w602_10,w602_11]
private theorem cov602 : dfaShardWords suffix602 6 = bucket602 := by decide +kernel
theorem close602 (v : List Int) (hv : v ∈ dfaShardWords suffix602 6) : ClosedSkeleton12 v := by
  rw [cov602] at hv
  simp only [bucket602,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k602_0
  · exact hv.symm ▸ k602_1
  · exact hv.symm ▸ k602_2
  · exact hv.symm ▸ k602_3
  · exact hv.symm ▸ k602_4
  · exact hv.symm ▸ k602_5
  · exact hv.symm ▸ k602_6
  · exact hv.symm ▸ k602_7
  · exact hv.symm ▸ k602_8
  · exact hv.symm ▸ k602_9
  · exact hv.symm ▸ k602_10
  · exact hv.symm ▸ k602_11
#print axioms close602
end AK3.Cost13.Batch
