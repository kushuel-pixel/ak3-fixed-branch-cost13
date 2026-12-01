import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix500 : List Int := [6,1,-6,-1,-1,-6]
private def w500_0 : List Int := [6,-1,-1,-1,-1,-1,6,1,-6,-1,-1,-6]
private theorem k500_0 : ClosedSkeleton12 w500_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w500_1 : List Int := [-1,-6,1,-6,-1,-1,6,1,-6,-1,-1,-6]
private theorem k500_1 : ClosedSkeleton12 w500_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w500_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w500_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w500_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w500_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w500_1 28 (by decide +kernel))
private def w500_2 : List Int := [-6,-6,1,1,-6,-1,6,1,-6,-1,-1,-6]
private theorem k500_2 : ClosedSkeleton12 w500_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w500_3 : List Int := [6,1,1,-6,-6,-1,6,1,-6,-1,-1,-6]
private theorem k500_3 : ClosedSkeleton12 w500_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w500_4 : List Int := [-6,-6,1,1,6,-1,6,1,-6,-1,-1,-6]
private theorem k500_4 : ClosedSkeleton12 w500_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w500_5 : List Int := [6,1,1,6,6,-1,6,1,-6,-1,-1,-6]
private theorem k500_5 : ClosedSkeleton12 w500_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w500_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w500_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w500_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w500_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w500_5 28 (by decide +kernel))
private def w500_6 : List Int := [6,-1,-6,-6,1,1,6,1,-6,-1,-1,-6]
private theorem k500_6 : ClosedSkeleton12 w500_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w500_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w500_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w500_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w500_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w500_6 28 (by decide +kernel))
private def w500_7 : List Int := [6,-1,6,6,1,1,6,1,-6,-1,-1,-6]
private theorem k500_7 : ClosedSkeleton12 w500_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w500_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w500_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w500_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w500_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w500_7 28 (by decide +kernel))
private def w500_8 : List Int := [-1,6,6,1,-6,1,6,1,-6,-1,-1,-6]
private theorem k500_8 : ClosedSkeleton12 w500_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w500_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w500_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w500_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w500_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w500_8 28 (by decide +kernel))
private def w500_9 : List Int := [-6,-6,-6,-6,-6,1,6,1,-6,-1,-1,-6]
private theorem k500_9 : ClosedSkeleton12 w500_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w500_10 : List Int := [-6,1,-6,-1,-1,6,6,1,-6,-1,-1,-6]
private theorem k500_10 : ClosedSkeleton12 w500_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w500_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w500_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w500_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w500_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w500_10 28 (by decide +kernel))
private def w500_11 : List Int := [6,6,1,-6,1,6,6,1,-6,-1,-1,-6]
private theorem k500_11 : ClosedSkeleton12 w500_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w500_12 : List Int := [-1,-1,6,1,6,6,6,1,-6,-1,-1,-6]
private theorem k500_12 : ClosedSkeleton12 w500_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket500 : List (List Int) := [w500_0,w500_1,w500_2,w500_3,w500_4,w500_5,w500_6,w500_7,w500_8,w500_9,w500_10,w500_11,w500_12]
private theorem cov500 : dfaShardWords suffix500 6 = bucket500 := by decide +kernel
theorem close500 (v : List Int) (hv : v ∈ dfaShardWords suffix500 6) : ClosedSkeleton12 v := by
  rw [cov500] at hv
  simp only [bucket500,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k500_0
  · exact hv.symm ▸ k500_1
  · exact hv.symm ▸ k500_2
  · exact hv.symm ▸ k500_3
  · exact hv.symm ▸ k500_4
  · exact hv.symm ▸ k500_5
  · exact hv.symm ▸ k500_6
  · exact hv.symm ▸ k500_7
  · exact hv.symm ▸ k500_8
  · exact hv.symm ▸ k500_9
  · exact hv.symm ▸ k500_10
  · exact hv.symm ▸ k500_11
  · exact hv.symm ▸ k500_12
#print axioms close500
end AK3.Cost13.Batch
