import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix588 : List Int := [1,1,6,1,1,-6]
private def w588_0 : List Int := [6,6,-1,-6,1,1,1,1,6,1,1,-6]
private theorem k588_0 : ClosedSkeleton12 w588_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w588_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w588_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w588_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w588_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w588_0 28 (by decide +kernel))
private def w588_1 : List Int := [1,1,6,1,-6,1,1,1,6,1,1,-6]
private theorem k588_1 : ClosedSkeleton12 w588_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w588_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w588_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w588_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w588_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w588_1 28 (by decide +kernel))
private def w588_2 : List Int := [-1,6,1,-6,-6,1,1,1,6,1,1,-6]
private theorem k588_2 : ClosedSkeleton12 w588_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w588_3 : List Int := [1,1,6,1,6,1,1,1,6,1,1,-6]
private theorem k588_3 : ClosedSkeleton12 w588_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w588_4 : List Int := [-1,6,1,6,6,1,1,1,6,1,1,-6]
private theorem k588_4 : ClosedSkeleton12 w588_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w588_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w588_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w588_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w588_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w588_4 28 (by decide +kernel))
private def w588_5 : List Int := [-1,-1,-6,-6,-1,-6,1,1,6,1,1,-6]
private theorem k588_5 : ClosedSkeleton12 w588_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w588_6 : List Int := [1,-6,-6,1,1,-6,1,1,6,1,1,-6]
private theorem k588_6 : ClosedSkeleton12 w588_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w588_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w588_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w588_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w588_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w588_6 28 (by decide +kernel))
private def w588_7 : List Int := [6,-1,-1,6,1,-6,1,1,6,1,1,-6]
private theorem k588_7 : ClosedSkeleton12 w588_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w588_8 : List Int := [-6,1,-6,-1,-6,-6,1,1,6,1,1,-6]
private theorem k588_8 : ClosedSkeleton12 w588_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w588_9 : List Int := [6,1,-6,1,-6,-6,1,1,6,1,1,-6]
private theorem k588_9 : ClosedSkeleton12 w588_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w588_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w588_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w588_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w588_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w588_9 28 (by decide +kernel))
private def w588_10 : List Int := [-6,-1,-1,-6,-1,6,1,1,6,1,1,-6]
private theorem k588_10 : ClosedSkeleton12 w588_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w588_11 : List Int := [6,-1,-1,-6,1,6,1,1,6,1,1,-6]
private theorem k588_11 : ClosedSkeleton12 w588_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w588_12 : List Int := [1,6,1,1,6,6,1,1,6,1,1,-6]
private theorem k588_12 : ClosedSkeleton12 w588_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w588_13 : List Int := [6,1,6,1,6,6,1,1,6,1,1,-6]
private theorem k588_13 : ClosedSkeleton12 w588_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket588 : List (List Int) := [w588_0,w588_1,w588_2,w588_3,w588_4,w588_5,w588_6,w588_7,w588_8,w588_9,w588_10,w588_11,w588_12,w588_13]
private theorem cov588 : dfaShardWords suffix588 6 = bucket588 := by decide +kernel
theorem close588 (v : List Int) (hv : v ∈ dfaShardWords suffix588 6) : ClosedSkeleton12 v := by
  rw [cov588] at hv
  simp only [bucket588,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k588_0
  · exact hv.symm ▸ k588_1
  · exact hv.symm ▸ k588_2
  · exact hv.symm ▸ k588_3
  · exact hv.symm ▸ k588_4
  · exact hv.symm ▸ k588_5
  · exact hv.symm ▸ k588_6
  · exact hv.symm ▸ k588_7
  · exact hv.symm ▸ k588_8
  · exact hv.symm ▸ k588_9
  · exact hv.symm ▸ k588_10
  · exact hv.symm ▸ k588_11
  · exact hv.symm ▸ k588_12
  · exact hv.symm ▸ k588_13
#print axioms close588
end AK3.Cost13.Batch
