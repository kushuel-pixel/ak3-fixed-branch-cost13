import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix17 : List Int := [-6,-6,-6,-1,-1,-1]
private def w17_0 : List Int := [1,-6,-1,6,-1,-1,-6,-6,-6,-1,-1,-1]
private theorem k17_0 : ClosedSkeleton12 w17_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w17_1 : List Int := [1,-6,1,6,-1,-1,-6,-6,-6,-1,-1,-1]
private theorem k17_1 : ClosedSkeleton12 w17_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w17_2 : List Int := [-1,6,6,1,6,-1,-6,-6,-6,-1,-1,-1]
private theorem k17_2 : ClosedSkeleton12 w17_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w17_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w17_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w17_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w17_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w17_2 28 (by decide +kernel))
private def w17_3 : List Int := [-1,-6,1,6,1,1,-6,-6,-6,-1,-1,-1]
private theorem k17_3 : ClosedSkeleton12 w17_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w17_4 : List Int := [-1,-1,-6,-6,-6,1,-6,-6,-6,-1,-1,-1]
private theorem k17_4 : ClosedSkeleton12 w17_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w17_5 : List Int := [1,6,6,-1,6,1,-6,-6,-6,-1,-1,-1]
private theorem k17_5 : ClosedSkeleton12 w17_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w17_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w17_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w17_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w17_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w17_5 28 (by decide +kernel))
private def w17_6 : List Int := [1,6,6,1,6,1,-6,-6,-6,-1,-1,-1]
private theorem k17_6 : ClosedSkeleton12 w17_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w17_7 : List Int := [-1,-1,6,6,6,1,-6,-6,-6,-1,-1,-1]
private theorem k17_7 : ClosedSkeleton12 w17_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w17_8 : List Int := [-1,6,-1,-1,-1,-6,-6,-6,-6,-1,-1,-1]
private theorem k17_8 : ClosedSkeleton12 w17_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w17_9 : List Int := [-1,6,1,1,1,-6,-6,-6,-6,-1,-1,-1]
private theorem k17_9 : ClosedSkeleton12 w17_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket17 : List (List Int) := [w17_0,w17_1,w17_2,w17_3,w17_4,w17_5,w17_6,w17_7,w17_8,w17_9]
private theorem cov17 : dfaShardWords suffix17 6 = bucket17 := by decide +kernel
theorem close17 (v : List Int) (hv : v ∈ dfaShardWords suffix17 6) : ClosedSkeleton12 v := by
  rw [cov17] at hv
  simp only [bucket17,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k17_0
  · exact hv.symm ▸ k17_1
  · exact hv.symm ▸ k17_2
  · exact hv.symm ▸ k17_3
  · exact hv.symm ▸ k17_4
  · exact hv.symm ▸ k17_5
  · exact hv.symm ▸ k17_6
  · exact hv.symm ▸ k17_7
  · exact hv.symm ▸ k17_8
  · exact hv.symm ▸ k17_9
#print axioms close17
end AK3.Cost13.Batch
