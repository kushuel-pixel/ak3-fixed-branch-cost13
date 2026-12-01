import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix511 : List Int := [1,6,6,-1,-1,-6]
private def w511_0 : List Int := [1,-6,-1,-1,-6,1,1,6,6,-1,-1,-6]
private theorem k511_0 : ClosedSkeleton12 w511_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w511_1 : List Int := [1,-6,1,1,-6,1,1,6,6,-1,-1,-6]
private theorem k511_1 : ClosedSkeleton12 w511_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w511_2 : List Int := [-6,-1,6,-1,6,1,1,6,6,-1,-1,-6]
private theorem k511_2 : ClosedSkeleton12 w511_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w511_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w511_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w511_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w511_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w511_2 28 (by decide +kernel))
private def w511_3 : List Int := [1,6,6,6,6,1,1,6,6,-1,-1,-6]
private theorem k511_3 : ClosedSkeleton12 w511_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w511_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w511_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w511_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w511_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w511_3 28 (by decide +kernel))
private def w511_4 : List Int := [-1,6,-1,-6,-1,-6,1,6,6,-1,-1,-6]
private theorem k511_4 : ClosedSkeleton12 w511_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w511_5 : List Int := [1,6,-1,6,-1,-6,1,6,6,-1,-1,-6]
private theorem k511_5 : ClosedSkeleton12 w511_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w511_6 : List Int := [-1,-6,-1,-6,1,-6,1,6,6,-1,-1,-6]
private theorem k511_6 : ClosedSkeleton12 w511_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w511_7 : List Int := [-6,1,6,6,1,-6,1,6,6,-1,-1,-6]
private theorem k511_7 : ClosedSkeleton12 w511_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w511_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w511_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w511_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w511_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w511_7 28 (by decide +kernel))
private def w511_8 : List Int := [-6,-6,-1,-1,-6,-6,1,6,6,-1,-1,-6]
private theorem k511_8 : ClosedSkeleton12 w511_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w511_9 : List Int := [6,-1,-6,-6,-1,6,1,6,6,-1,-1,-6]
private theorem k511_9 : ClosedSkeleton12 w511_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w511_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w511_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w511_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w511_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w511_9 28 (by decide +kernel))
private def w511_10 : List Int := [6,-1,6,6,-1,6,1,6,6,-1,-1,-6]
private theorem k511_10 : ClosedSkeleton12 w511_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w511_11 : List Int := [6,1,1,1,1,6,1,6,6,-1,-1,-6]
private theorem k511_11 : ClosedSkeleton12 w511_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w511_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w511_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w511_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w511_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w511_11 28 (by decide +kernel))
private def w511_12 : List Int := [-1,-6,1,-6,1,6,1,6,6,-1,-1,-6]
private theorem k511_12 : ClosedSkeleton12 w511_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket511 : List (List Int) := [w511_0,w511_1,w511_2,w511_3,w511_4,w511_5,w511_6,w511_7,w511_8,w511_9,w511_10,w511_11,w511_12]
private theorem cov511 : dfaShardWords suffix511 6 = bucket511 := by decide +kernel
theorem close511 (v : List Int) (hv : v ∈ dfaShardWords suffix511 6) : ClosedSkeleton12 v := by
  rw [cov511] at hv
  simp only [bucket511,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k511_0
  · exact hv.symm ▸ k511_1
  · exact hv.symm ▸ k511_2
  · exact hv.symm ▸ k511_3
  · exact hv.symm ▸ k511_4
  · exact hv.symm ▸ k511_5
  · exact hv.symm ▸ k511_6
  · exact hv.symm ▸ k511_7
  · exact hv.symm ▸ k511_8
  · exact hv.symm ▸ k511_9
  · exact hv.symm ▸ k511_10
  · exact hv.symm ▸ k511_11
  · exact hv.symm ▸ k511_12
#print axioms close511
end AK3.Cost13.Batch
