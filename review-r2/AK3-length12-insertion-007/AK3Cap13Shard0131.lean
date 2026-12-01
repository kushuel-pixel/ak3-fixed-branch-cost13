import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix131 : List Int := [6,1,6,1,-6,-1]
private def w131_0 : List Int := [6,1,-6,-1,-1,-1,6,1,6,1,-6,-1]
private theorem k131_0 : ClosedSkeleton12 w131_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w131_1 : List Int := [6,6,1,-6,-1,-1,6,1,6,1,-6,-1]
private theorem k131_1 : ClosedSkeleton12 w131_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w131_2 : List Int := [1,1,6,-1,-6,-1,6,1,6,1,-6,-1]
private theorem k131_2 : ClosedSkeleton12 w131_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w131_3 : List Int := [1,6,-1,-6,-6,-1,6,1,6,1,-6,-1]
private theorem k131_3 : ClosedSkeleton12 w131_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w131_4 : List Int := [-1,-1,6,-1,6,-1,6,1,6,1,-6,-1]
private theorem k131_4 : ClosedSkeleton12 w131_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w131_5 : List Int := [-1,6,-1,6,6,-1,6,1,6,1,-6,-1]
private theorem k131_5 : ClosedSkeleton12 w131_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w131_6 : List Int := [6,1,-6,1,1,1,6,1,6,1,-6,-1]
private theorem k131_6 : ClosedSkeleton12 w131_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w131_7 : List Int := [1,1,-6,-1,-6,1,6,1,6,1,-6,-1]
private theorem k131_7 : ClosedSkeleton12 w131_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w131_8 : List Int := [-1,-6,-1,6,6,1,6,1,6,1,-6,-1]
private theorem k131_8 : ClosedSkeleton12 w131_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w131_9 : List Int := [1,-6,-6,-1,-1,6,6,1,6,1,-6,-1]
private theorem k131_9 : ClosedSkeleton12 w131_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w131_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w131_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w131_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w131_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w131_9 28 (by decide +kernel))
private def w131_10 : List Int := [-1,-1,-6,-6,1,6,6,1,6,1,-6,-1]
private theorem k131_10 : ClosedSkeleton12 w131_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w131_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w131_10 10 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w131_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w131_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w131_10 28 (by decide +kernel))
private def w131_11 : List Int := [6,-1,-6,-1,6,6,6,1,6,1,-6,-1]
private theorem k131_11 : ClosedSkeleton12 w131_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w131_12 : List Int := [6,-1,6,-1,6,6,6,1,6,1,-6,-1]
private theorem k131_12 : ClosedSkeleton12 w131_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket131 : List (List Int) := [w131_0,w131_1,w131_2,w131_3,w131_4,w131_5,w131_6,w131_7,w131_8,w131_9,w131_10,w131_11,w131_12]
private theorem cov131 : dfaShardWords suffix131 6 = bucket131 := by decide +kernel
theorem close131 (v : List Int) (hv : v ∈ dfaShardWords suffix131 6) : ClosedSkeleton12 v := by
  rw [cov131] at hv
  simp only [bucket131,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k131_0
  · exact hv.symm ▸ k131_1
  · exact hv.symm ▸ k131_2
  · exact hv.symm ▸ k131_3
  · exact hv.symm ▸ k131_4
  · exact hv.symm ▸ k131_5
  · exact hv.symm ▸ k131_6
  · exact hv.symm ▸ k131_7
  · exact hv.symm ▸ k131_8
  · exact hv.symm ▸ k131_9
  · exact hv.symm ▸ k131_10
  · exact hv.symm ▸ k131_11
  · exact hv.symm ▸ k131_12
#print axioms close131
end AK3.Cost13.Batch
