import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix807 : List Int := [-1,6,6,6,-1,6]
private def w807_0 : List Int := [-6,-1,-1,-1,-1,-1,-1,6,6,6,-1,6]
private theorem k807_0 : ClosedSkeleton12 w807_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w807_1 : List Int := [-1,-1,-1,-1,-6,-1,-1,6,6,6,-1,6]
private theorem k807_1 : ClosedSkeleton12 w807_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w807_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w807_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w807_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w807_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w807_1 28 (by decide +kernel))
private def w807_2 : List Int := [-6,1,6,-1,-1,-6,-1,6,6,6,-1,6]
private theorem k807_2 : ClosedSkeleton12 w807_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w807_3 : List Int := [6,6,1,6,-1,-6,-1,6,6,6,-1,6]
private theorem k807_3 : ClosedSkeleton12 w807_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w807_4 : List Int := [-6,1,6,1,1,-6,-1,6,6,6,-1,6]
private theorem k807_4 : ClosedSkeleton12 w807_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w807_5 : List Int := [6,6,1,6,1,-6,-1,6,6,6,-1,6]
private theorem k807_5 : ClosedSkeleton12 w807_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w807_6 : List Int := [-1,-6,-1,-6,-6,-6,-1,6,6,6,-1,6]
private theorem k807_6 : ClosedSkeleton12 w807_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w807_7 : List Int := [-6,-6,1,-6,-1,6,-1,6,6,6,-1,6]
private theorem k807_7 : ClosedSkeleton12 w807_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w807_8 : List Int := [6,1,-6,1,1,6,-1,6,6,6,-1,6]
private theorem k807_8 : ClosedSkeleton12 w807_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w807_9 : List Int := [-1,-6,-1,6,6,6,-1,6,6,6,-1,6]
private theorem k807_9 : ClosedSkeleton12 w807_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w807_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w807_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w807_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w807_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w807_9 28 (by decide +kernel))
def bucket807 : List (List Int) := [w807_0,w807_1,w807_2,w807_3,w807_4,w807_5,w807_6,w807_7,w807_8,w807_9]
private theorem cov807 : dfaShardWords suffix807 6 = bucket807 := by decide +kernel
theorem close807 (v : List Int) (hv : v ∈ dfaShardWords suffix807 6) : ClosedSkeleton12 v := by
  rw [cov807] at hv
  simp only [bucket807,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k807_0
  · exact hv.symm ▸ k807_1
  · exact hv.symm ▸ k807_2
  · exact hv.symm ▸ k807_3
  · exact hv.symm ▸ k807_4
  · exact hv.symm ▸ k807_5
  · exact hv.symm ▸ k807_6
  · exact hv.symm ▸ k807_7
  · exact hv.symm ▸ k807_8
  · exact hv.symm ▸ k807_9
#print axioms close807
end AK3.Cost13.Batch
