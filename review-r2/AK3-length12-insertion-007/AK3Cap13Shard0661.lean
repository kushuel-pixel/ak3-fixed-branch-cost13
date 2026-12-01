import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix661 : List Int := [-6,1,-6,-1,-6,-6]
private def w661_0 : List Int := [-1,-6,-6,-1,-1,-1,-6,1,-6,-1,-6,-6]
private theorem k661_0 : ClosedSkeleton12 w661_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w661_1 : List Int := [-1,6,-1,-1,-6,-1,-6,1,-6,-1,-6,-6]
private theorem k661_1 : ClosedSkeleton12 w661_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w661_2 : List Int := [-6,-1,-6,1,-6,-1,-6,1,-6,-1,-6,-6]
private theorem k661_2 : ClosedSkeleton12 w661_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w661_3 : List Int := [-1,6,-1,-1,6,-1,-6,1,-6,-1,-6,-6]
private theorem k661_3 : ClosedSkeleton12 w661_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w661_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w661_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w661_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w661_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w661_3 28 (by decide +kernel))
private def w661_4 : List Int := [-6,-1,-6,1,6,-1,-6,1,-6,-1,-6,-6]
private theorem k661_4 : ClosedSkeleton12 w661_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w661_5 : List Int := [-1,-6,-6,1,1,1,-6,1,-6,-1,-6,-6]
private theorem k661_5 : ClosedSkeleton12 w661_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w661_6 : List Int := [1,6,1,1,-6,1,-6,1,-6,-1,-6,-6]
private theorem k661_6 : ClosedSkeleton12 w661_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w661_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w661_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w661_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w661_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w661_6 28 (by decide +kernel))
private def w661_7 : List Int := [6,1,6,1,-6,1,-6,1,-6,-1,-6,-6]
private theorem k661_7 : ClosedSkeleton12 w661_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w661_8 : List Int := [-6,1,-6,-1,6,1,-6,1,-6,-1,-6,-6]
private theorem k661_8 : ClosedSkeleton12 w661_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w661_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w661_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w661_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w661_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w661_8 28 (by decide +kernel))
private def w661_9 : List Int := [6,1,-6,1,6,1,-6,1,-6,-1,-6,-6]
private theorem k661_9 : ClosedSkeleton12 w661_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w661_10 : List Int := [-6,-1,-1,-1,-1,-6,-6,1,-6,-1,-6,-6]
private theorem k661_10 : ClosedSkeleton12 w661_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w661_11 : List Int := [-1,-1,-1,-1,-6,-6,-6,1,-6,-1,-6,-6]
private theorem k661_11 : ClosedSkeleton12 w661_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w661_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w661_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w661_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w661_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w661_11 28 (by decide +kernel))
def bucket661 : List (List Int) := [w661_0,w661_1,w661_2,w661_3,w661_4,w661_5,w661_6,w661_7,w661_8,w661_9,w661_10,w661_11]
private theorem cov661 : dfaShardWords suffix661 6 = bucket661 := by decide +kernel
theorem close661 (v : List Int) (hv : v ∈ dfaShardWords suffix661 6) : ClosedSkeleton12 v := by
  rw [cov661] at hv
  simp only [bucket661,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k661_0
  · exact hv.symm ▸ k661_1
  · exact hv.symm ▸ k661_2
  · exact hv.symm ▸ k661_3
  · exact hv.symm ▸ k661_4
  · exact hv.symm ▸ k661_5
  · exact hv.symm ▸ k661_6
  · exact hv.symm ▸ k661_7
  · exact hv.symm ▸ k661_8
  · exact hv.symm ▸ k661_9
  · exact hv.symm ▸ k661_10
  · exact hv.symm ▸ k661_11
#print axioms close661
end AK3.Cost13.Batch
