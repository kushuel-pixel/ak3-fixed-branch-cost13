import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix144 : List Int := [1,1,1,-6,-6,-1]
private def w144_0 : List Int := [-1,-6,1,1,1,1,1,1,1,-6,-6,-1]
private theorem k144_0 : ClosedSkeleton12 w144_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w144_1 : List Int := [-6,-6,-6,-1,-6,1,1,1,1,-6,-6,-1]
private theorem k144_1 : ClosedSkeleton12 w144_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w144_2 : List Int := [6,6,6,-1,-6,1,1,1,1,-6,-6,-1]
private theorem k144_2 : ClosedSkeleton12 w144_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w144_3 : List Int := [-6,-1,-6,-6,-6,1,1,1,1,-6,-6,-1]
private theorem k144_3 : ClosedSkeleton12 w144_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w144_4 : List Int := [-6,-1,6,6,6,1,1,1,1,-6,-6,-1]
private theorem k144_4 : ClosedSkeleton12 w144_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w144_5 : List Int := [-6,1,1,6,1,-6,1,1,1,-6,-6,-1]
private theorem k144_5 : ClosedSkeleton12 w144_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w144_6 : List Int := [6,-1,-6,1,-6,-6,1,1,1,-6,-6,-1]
private theorem k144_6 : ClosedSkeleton12 w144_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w144_7 : List Int := [6,-1,6,1,-6,-6,1,1,1,-6,-6,-1]
private theorem k144_7 : ClosedSkeleton12 w144_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w144_8 : List Int := [-6,-6,-1,-1,-1,6,1,1,1,-6,-6,-1]
private theorem k144_8 : ClosedSkeleton12 w144_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w144_9 : List Int := [-6,-6,1,1,1,6,1,1,1,-6,-6,-1]
private theorem k144_9 : ClosedSkeleton12 w144_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w144_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w144_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w144_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w144_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w144_9 28 (by decide +kernel))
private def w144_10 : List Int := [6,1,1,-6,1,6,1,1,1,-6,-6,-1]
private theorem k144_10 : ClosedSkeleton12 w144_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w144_11 : List Int := [6,1,1,6,1,6,1,1,1,-6,-6,-1]
private theorem k144_11 : ClosedSkeleton12 w144_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w144_12 : List Int := [-6,-1,6,1,6,6,1,1,1,-6,-6,-1]
private theorem k144_12 : ClosedSkeleton12 w144_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w144_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w144_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w144_12 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w144_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w144_12 28 gates3 roots3) links3 (by decide +kernel)))
def bucket144 : List (List Int) := [w144_0,w144_1,w144_2,w144_3,w144_4,w144_5,w144_6,w144_7,w144_8,w144_9,w144_10,w144_11,w144_12]
private theorem cov144 : dfaShardWords suffix144 6 = bucket144 := by decide +kernel
theorem close144 (v : List Int) (hv : v ∈ dfaShardWords suffix144 6) : ClosedSkeleton12 v := by
  rw [cov144] at hv
  simp only [bucket144,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k144_0
  · exact hv.symm ▸ k144_1
  · exact hv.symm ▸ k144_2
  · exact hv.symm ▸ k144_3
  · exact hv.symm ▸ k144_4
  · exact hv.symm ▸ k144_5
  · exact hv.symm ▸ k144_6
  · exact hv.symm ▸ k144_7
  · exact hv.symm ▸ k144_8
  · exact hv.symm ▸ k144_9
  · exact hv.symm ▸ k144_10
  · exact hv.symm ▸ k144_11
  · exact hv.symm ▸ k144_12
#print axioms close144
end AK3.Cost13.Batch
