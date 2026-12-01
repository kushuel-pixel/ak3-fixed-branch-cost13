import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix147 : List Int := [-1,-6,1,-6,-6,-1]
private def w147_0 : List Int := [-1,-1,-1,-1,-1,-1,-1,-6,1,-6,-6,-1]
private theorem k147_0 : ClosedSkeleton12 w147_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w147_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w147_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w147_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w147_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w147_0 28 (by decide +kernel))
private def w147_1 : List Int := [-6,1,1,6,-1,-1,-1,-6,1,-6,-6,-1]
private theorem k147_1 : ClosedSkeleton12 w147_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w147_2 : List Int := [6,1,6,-1,-6,-1,-1,-6,1,-6,-6,-1]
private theorem k147_2 : ClosedSkeleton12 w147_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w147_3 : List Int := [1,-6,-1,-1,6,-1,-1,-6,1,-6,-6,-1]
private theorem k147_3 : ClosedSkeleton12 w147_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w147_4 : List Int := [1,-6,1,1,6,-1,-1,-6,1,-6,-6,-1]
private theorem k147_4 : ClosedSkeleton12 w147_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w147_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w147_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w147_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w147_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w147_4 28 (by decide +kernel))
private def w147_5 : List Int := [1,6,1,-6,-1,-6,-1,-6,1,-6,-6,-1]
private theorem k147_5 : ClosedSkeleton12 w147_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w147_6 : List Int := [6,-1,-6,-6,1,-6,-1,-6,1,-6,-6,-1]
private theorem k147_6 : ClosedSkeleton12 w147_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w147_7 : List Int := [6,-1,6,6,1,-6,-1,-6,1,-6,-6,-1]
private theorem k147_7 : ClosedSkeleton12 w147_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w147_8 : List Int := [-1,6,6,1,-6,-6,-1,-6,1,-6,-6,-1]
private theorem k147_8 : ClosedSkeleton12 w147_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w147_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w147_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w147_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w147_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w147_8 28 (by decide +kernel))
private def w147_9 : List Int := [-6,-6,-6,-6,-6,-6,-1,-6,1,-6,-6,-1]
private theorem k147_9 : ClosedSkeleton12 w147_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w147_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w147_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w147_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w147_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w147_9 28 (by decide +kernel))
private def w147_10 : List Int := [1,1,-6,-1,-1,6,-1,-6,1,-6,-6,-1]
private theorem k147_10 : ClosedSkeleton12 w147_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w147_11 : List Int := [6,6,6,6,6,6,-1,-6,1,-6,-6,-1]
private theorem k147_11 : ClosedSkeleton12 w147_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w147_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w147_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w147_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w147_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w147_11 28 (by decide +kernel))
def bucket147 : List (List Int) := [w147_0,w147_1,w147_2,w147_3,w147_4,w147_5,w147_6,w147_7,w147_8,w147_9,w147_10,w147_11]
private theorem cov147 : dfaShardWords suffix147 6 = bucket147 := by decide +kernel
theorem close147 (v : List Int) (hv : v ∈ dfaShardWords suffix147 6) : ClosedSkeleton12 v := by
  rw [cov147] at hv
  simp only [bucket147,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k147_0
  · exact hv.symm ▸ k147_1
  · exact hv.symm ▸ k147_2
  · exact hv.symm ▸ k147_3
  · exact hv.symm ▸ k147_4
  · exact hv.symm ▸ k147_5
  · exact hv.symm ▸ k147_6
  · exact hv.symm ▸ k147_7
  · exact hv.symm ▸ k147_8
  · exact hv.symm ▸ k147_9
  · exact hv.symm ▸ k147_10
  · exact hv.symm ▸ k147_11
#print axioms close147
end AK3.Cost13.Batch
