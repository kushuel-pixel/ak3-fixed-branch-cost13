import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix590 : List Int := [6,1,6,1,1,-6]
private def w590_0 : List Int := [1,-6,-1,6,-1,-1,6,1,6,1,1,-6]
private theorem k590_0 : ClosedSkeleton12 w590_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w590_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w590_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w590_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w590_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w590_0 28 (by decide +kernel))
private def w590_1 : List Int := [1,-6,1,6,-1,-1,6,1,6,1,1,-6]
private theorem k590_1 : ClosedSkeleton12 w590_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w590_2 : List Int := [-1,6,6,1,6,-1,6,1,6,1,1,-6]
private theorem k590_2 : ClosedSkeleton12 w590_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w590_3 : List Int := [-1,-6,1,6,1,1,6,1,6,1,1,-6]
private theorem k590_3 : ClosedSkeleton12 w590_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w590_4 : List Int := [-1,-1,-6,-6,-6,1,6,1,6,1,1,-6]
private theorem k590_4 : ClosedSkeleton12 w590_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w590_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w590_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w590_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w590_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w590_4 28 (by decide +kernel))
private def w590_5 : List Int := [1,6,6,-1,6,1,6,1,6,1,1,-6]
private theorem k590_5 : ClosedSkeleton12 w590_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w590_6 : List Int := [1,6,6,1,6,1,6,1,6,1,1,-6]
private theorem k590_6 : ClosedSkeleton12 w590_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w590_7 : List Int := [-1,-1,6,6,6,1,6,1,6,1,1,-6]
private theorem k590_7 : ClosedSkeleton12 w590_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w590_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w590_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w590_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w590_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w590_7 28 (by decide +kernel))
private def w590_8 : List Int := [-1,-6,-1,-1,-1,6,6,1,6,1,1,-6]
private theorem k590_8 : ClosedSkeleton12 w590_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w590_9 : List Int := [-1,-1,-1,-6,-1,6,6,1,6,1,1,-6]
private theorem k590_9 : ClosedSkeleton12 w590_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w590_10 : List Int := [1,1,1,-6,-1,6,6,1,6,1,1,-6]
private theorem k590_10 : ClosedSkeleton12 w590_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w590_11 : List Int := [-1,-6,1,1,1,6,6,1,6,1,1,-6]
private theorem k590_11 : ClosedSkeleton12 w590_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w590_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w590_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w590_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w590_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w590_11 28 (by decide +kernel))
private def w590_12 : List Int := [-6,-1,6,6,6,6,6,1,6,1,1,-6]
private theorem k590_12 : ClosedSkeleton12 w590_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket590 : List (List Int) := [w590_0,w590_1,w590_2,w590_3,w590_4,w590_5,w590_6,w590_7,w590_8,w590_9,w590_10,w590_11,w590_12]
private theorem cov590 : dfaShardWords suffix590 6 = bucket590 := by decide +kernel
theorem close590 (v : List Int) (hv : v ∈ dfaShardWords suffix590 6) : ClosedSkeleton12 v := by
  rw [cov590] at hv
  simp only [bucket590,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k590_0
  · exact hv.symm ▸ k590_1
  · exact hv.symm ▸ k590_2
  · exact hv.symm ▸ k590_3
  · exact hv.symm ▸ k590_4
  · exact hv.symm ▸ k590_5
  · exact hv.symm ▸ k590_6
  · exact hv.symm ▸ k590_7
  · exact hv.symm ▸ k590_8
  · exact hv.symm ▸ k590_9
  · exact hv.symm ▸ k590_10
  · exact hv.symm ▸ k590_11
  · exact hv.symm ▸ k590_12
#print axioms close590
end AK3.Cost13.Batch
