import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix100 : List Int := [-6,-1,6,-1,-6,-1]
private def w100_0 : List Int := [-1,6,-1,-1,-1,-1,-6,-1,6,-1,-6,-1]
private theorem k100_0 : ClosedSkeleton12 w100_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w100_1 : List Int := [-6,-6,-6,-1,6,-1,-6,-1,6,-1,-6,-1]
private theorem k100_1 : ClosedSkeleton12 w100_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w100_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w100_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w100_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w100_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w100_1 28 (by decide +kernel))
private def w100_2 : List Int := [6,6,6,-1,6,-1,-6,-1,6,-1,-6,-1]
private theorem k100_2 : ClosedSkeleton12 w100_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w100_3 : List Int := [6,6,-1,-6,1,1,-6,-1,6,-1,-6,-1]
private theorem k100_3 : ClosedSkeleton12 w100_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w100_4 : List Int := [1,1,6,1,-6,1,-6,-1,6,-1,-6,-1]
private theorem k100_4 : ClosedSkeleton12 w100_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w100_5 : List Int := [-1,6,1,-6,-6,1,-6,-1,6,-1,-6,-1]
private theorem k100_5 : ClosedSkeleton12 w100_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w100_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w100_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w100_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w100_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w100_5 28 (by decide +kernel))
private def w100_6 : List Int := [1,1,6,1,6,1,-6,-1,6,-1,-6,-1]
private theorem k100_6 : ClosedSkeleton12 w100_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w100_7 : List Int := [-1,6,1,6,6,1,-6,-1,6,-1,-6,-1]
private theorem k100_7 : ClosedSkeleton12 w100_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w100_8 : List Int := [-1,-1,-6,-6,-1,-6,-6,-1,6,-1,-6,-1]
private theorem k100_8 : ClosedSkeleton12 w100_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w100_9 : List Int := [1,-6,-6,1,1,-6,-6,-1,6,-1,-6,-1]
private theorem k100_9 : ClosedSkeleton12 w100_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w100_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w100_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w100_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w100_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w100_9 28 (by decide +kernel))
private def w100_10 : List Int := [6,-1,-1,6,1,-6,-6,-1,6,-1,-6,-1]
private theorem k100_10 : ClosedSkeleton12 w100_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w100_11 : List Int := [-6,1,-6,-1,-6,-6,-6,-1,6,-1,-6,-1]
private theorem k100_11 : ClosedSkeleton12 w100_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w100_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w100_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w100_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w100_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w100_11 28 (by decide +kernel))
private def w100_12 : List Int := [6,1,-6,1,-6,-6,-6,-1,6,-1,-6,-1]
private theorem k100_12 : ClosedSkeleton12 w100_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket100 : List (List Int) := [w100_0,w100_1,w100_2,w100_3,w100_4,w100_5,w100_6,w100_7,w100_8,w100_9,w100_10,w100_11,w100_12]
private theorem cov100 : dfaShardWords suffix100 6 = bucket100 := by decide +kernel
theorem close100 (v : List Int) (hv : v ∈ dfaShardWords suffix100 6) : ClosedSkeleton12 v := by
  rw [cov100] at hv
  simp only [bucket100,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k100_0
  · exact hv.symm ▸ k100_1
  · exact hv.symm ▸ k100_2
  · exact hv.symm ▸ k100_3
  · exact hv.symm ▸ k100_4
  · exact hv.symm ▸ k100_5
  · exact hv.symm ▸ k100_6
  · exact hv.symm ▸ k100_7
  · exact hv.symm ▸ k100_8
  · exact hv.symm ▸ k100_9
  · exact hv.symm ▸ k100_10
  · exact hv.symm ▸ k100_11
  · exact hv.symm ▸ k100_12
#print axioms close100
end AK3.Cost13.Batch
