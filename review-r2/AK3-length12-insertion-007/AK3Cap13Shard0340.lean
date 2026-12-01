import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix340 : List Int := [1,-6,-6,-1,-6,1]
private def w340_0 : List Int := [1,6,1,-6,1,1,1,-6,-6,-1,-6,1]
private theorem k340_0 : ClosedSkeleton12 w340_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w340_1 : List Int := [-6,-6,1,1,-6,1,1,-6,-6,-1,-6,1]
private theorem k340_1 : ClosedSkeleton12 w340_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w340_2 : List Int := [6,1,1,-6,-6,1,1,-6,-6,-1,-6,1]
private theorem k340_2 : ClosedSkeleton12 w340_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w340_3 : List Int := [-6,-6,1,1,6,1,1,-6,-6,-1,-6,1]
private theorem k340_3 : ClosedSkeleton12 w340_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w340_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w340_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w340_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w340_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w340_3 28 (by decide +kernel))
private def w340_4 : List Int := [6,1,1,6,6,1,1,-6,-6,-1,-6,1]
private theorem k340_4 : ClosedSkeleton12 w340_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w340_5 : List Int := [-6,-1,6,-1,-1,6,1,-6,-6,-1,-6,1]
private theorem k340_5 : ClosedSkeleton12 w340_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w340_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w340_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w340_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w340_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w340_5 28 (by decide +kernel))
private def w340_6 : List Int := [1,-6,-6,-6,-1,6,1,-6,-6,-1,-6,1]
private theorem k340_6 : ClosedSkeleton12 w340_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w340_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w340_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w340_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w340_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w340_6 28 (by decide +kernel))
private def w340_7 : List Int := [1,6,6,6,-1,6,1,-6,-6,-1,-6,1]
private theorem k340_7 : ClosedSkeleton12 w340_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w340_8 : List Int := [-1,-6,-6,-6,1,6,1,-6,-6,-1,-6,1]
private theorem k340_8 : ClosedSkeleton12 w340_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w340_9 : List Int := [6,6,-1,6,1,6,1,-6,-6,-1,-6,1]
private theorem k340_9 : ClosedSkeleton12 w340_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w340_10 : List Int := [-1,6,6,6,1,6,1,-6,-6,-1,-6,1]
private theorem k340_10 : ClosedSkeleton12 w340_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w340_11 : List Int := [-6,-1,-1,-1,6,6,1,-6,-6,-1,-6,1]
private theorem k340_11 : ClosedSkeleton12 w340_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w340_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w340_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w340_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w340_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w340_11 28 (by decide +kernel))
private def w340_12 : List Int := [-6,1,1,1,6,6,1,-6,-6,-1,-6,1]
private theorem k340_12 : ClosedSkeleton12 w340_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w340_13 : List Int := [1,1,-6,1,6,6,1,-6,-6,-1,-6,1]
private theorem k340_13 : ClosedSkeleton12 w340_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket340 : List (List Int) := [w340_0,w340_1,w340_2,w340_3,w340_4,w340_5,w340_6,w340_7,w340_8,w340_9,w340_10,w340_11,w340_12,w340_13]
private theorem cov340 : dfaShardWords suffix340 6 = bucket340 := by decide +kernel
theorem close340 (v : List Int) (hv : v ∈ dfaShardWords suffix340 6) : ClosedSkeleton12 v := by
  rw [cov340] at hv
  simp only [bucket340,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k340_0
  · exact hv.symm ▸ k340_1
  · exact hv.symm ▸ k340_2
  · exact hv.symm ▸ k340_3
  · exact hv.symm ▸ k340_4
  · exact hv.symm ▸ k340_5
  · exact hv.symm ▸ k340_6
  · exact hv.symm ▸ k340_7
  · exact hv.symm ▸ k340_8
  · exact hv.symm ▸ k340_9
  · exact hv.symm ▸ k340_10
  · exact hv.symm ▸ k340_11
  · exact hv.symm ▸ k340_12
  · exact hv.symm ▸ k340_13
#print axioms close340
end AK3.Cost13.Batch
