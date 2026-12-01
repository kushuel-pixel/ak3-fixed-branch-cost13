import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix744 : List Int := [-1,-6,-6,-1,-1,6]
private def w744_0 : List Int := [-6,-1,-1,-6,-1,-1,-1,-6,-6,-1,-1,6]
private theorem k744_0 : ClosedSkeleton12 w744_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w744_1 : List Int := [-6,-1,-6,-1,-6,-1,-1,-6,-6,-1,-1,6]
private theorem k744_1 : ClosedSkeleton12 w744_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w744_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w744_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w744_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w744_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w744_1 28 (by decide +kernel))
private def w744_2 : List Int := [-1,6,1,1,-6,-1,-1,-6,-6,-1,-1,6]
private theorem k744_2 : ClosedSkeleton12 w744_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w744_3 : List Int := [1,6,1,1,6,-1,-1,-6,-6,-1,-1,6]
private theorem k744_3 : ClosedSkeleton12 w744_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w744_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w744_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w744_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w744_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w744_3 28 (by decide +kernel))
private def w744_4 : List Int := [6,1,6,1,6,-1,-1,-6,-6,-1,-1,6]
private theorem k744_4 : ClosedSkeleton12 w744_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w744_5 : List Int := [6,-1,-6,-6,-1,-6,-1,-6,-6,-1,-1,6]
private theorem k744_5 : ClosedSkeleton12 w744_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w744_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w744_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w744_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w744_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w744_5 28 (by decide +kernel))
private def w744_6 : List Int := [6,-1,6,6,-1,-6,-1,-6,-6,-1,-1,6]
private theorem k744_6 : ClosedSkeleton12 w744_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w744_7 : List Int := [6,1,1,1,1,-6,-1,-6,-6,-1,-1,6]
private theorem k744_7 : ClosedSkeleton12 w744_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w744_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w744_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w744_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w744_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w744_7 28 (by decide +kernel))
private def w744_8 : List Int := [-1,-6,1,-6,1,-6,-1,-6,-6,-1,-1,6]
private theorem k744_8 : ClosedSkeleton12 w744_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w744_9 : List Int := [1,-6,-6,1,-6,-6,-1,-6,-6,-1,-1,6]
private theorem k744_9 : ClosedSkeleton12 w744_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w744_10 : List Int := [-1,-1,6,-1,-1,6,-1,-6,-6,-1,-1,6]
private theorem k744_10 : ClosedSkeleton12 w744_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w744_11 : List Int := [-1,6,-1,6,-1,6,-1,-6,-6,-1,-1,6]
private theorem k744_11 : ClosedSkeleton12 w744_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w744_12 : List Int := [1,-6,-1,-6,1,6,-1,-6,-6,-1,-1,6]
private theorem k744_12 : ClosedSkeleton12 w744_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w744_13 : List Int := [1,-6,1,-6,1,6,-1,-6,-6,-1,-1,6]
private theorem k744_13 : ClosedSkeleton12 w744_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w744_14 : List Int := [-6,-6,-1,-1,6,6,-1,-6,-6,-1,-1,6]
private theorem k744_14 : ClosedSkeleton12 w744_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket744 : List (List Int) := [w744_0,w744_1,w744_2,w744_3,w744_4,w744_5,w744_6,w744_7,w744_8,w744_9,w744_10,w744_11,w744_12,w744_13,w744_14]
private theorem cov744 : dfaShardWords suffix744 6 = bucket744 := by decide +kernel
theorem close744 (v : List Int) (hv : v ∈ dfaShardWords suffix744 6) : ClosedSkeleton12 v := by
  rw [cov744] at hv
  simp only [bucket744,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k744_0
  · exact hv.symm ▸ k744_1
  · exact hv.symm ▸ k744_2
  · exact hv.symm ▸ k744_3
  · exact hv.symm ▸ k744_4
  · exact hv.symm ▸ k744_5
  · exact hv.symm ▸ k744_6
  · exact hv.symm ▸ k744_7
  · exact hv.symm ▸ k744_8
  · exact hv.symm ▸ k744_9
  · exact hv.symm ▸ k744_10
  · exact hv.symm ▸ k744_11
  · exact hv.symm ▸ k744_12
  · exact hv.symm ▸ k744_13
  · exact hv.symm ▸ k744_14
#print axioms close744
end AK3.Cost13.Batch
