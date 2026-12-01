import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix722 : List Int := [6,-1,-6,-6,-6,-6]
private def w722_0 : List Int := [-6,-1,6,6,-1,-1,6,-1,-6,-6,-6,-6]
private theorem k722_0 : ClosedSkeleton12 w722_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w722_1 : List Int := [1,-6,-6,-1,-6,-1,6,-1,-6,-6,-6,-6]
private theorem k722_1 : ClosedSkeleton12 w722_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w722_2 : List Int := [1,6,-1,-6,1,1,6,-1,-6,-6,-6,-6]
private theorem k722_2 : ClosedSkeleton12 w722_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w722_3 : List Int := [6,6,1,1,-6,1,6,-1,-6,-6,-6,-6]
private theorem k722_3 : ClosedSkeleton12 w722_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w722_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w722_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w722_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w722_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w722_3 28 (by decide +kernel))
private def w722_4 : List Int := [-1,-1,-1,-1,6,1,6,-1,-6,-6,-6,-6]
private theorem k722_4 : ClosedSkeleton12 w722_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w722_5 : List Int := [-6,1,1,6,6,1,6,-1,-6,-6,-6,-6]
private theorem k722_5 : ClosedSkeleton12 w722_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w722_6 : List Int := [-6,-1,-6,-1,-1,6,6,-1,-6,-6,-6,-6]
private theorem k722_6 : ClosedSkeleton12 w722_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w722_7 : List Int := [6,6,-1,-6,1,6,6,-1,-6,-6,-6,-6]
private theorem k722_7 : ClosedSkeleton12 w722_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w722_8 : List Int := [1,1,6,1,6,6,6,-1,-6,-6,-6,-6]
private theorem k722_8 : ClosedSkeleton12 w722_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w722_9 : List Int := [-1,6,1,6,6,6,6,-1,-6,-6,-6,-6]
private theorem k722_9 : ClosedSkeleton12 w722_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w722_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w722_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w722_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w722_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w722_9 28 (by decide +kernel))
def bucket722 : List (List Int) := [w722_0,w722_1,w722_2,w722_3,w722_4,w722_5,w722_6,w722_7,w722_8,w722_9]
private theorem cov722 : dfaShardWords suffix722 6 = bucket722 := by decide +kernel
theorem close722 (v : List Int) (hv : v ∈ dfaShardWords suffix722 6) : ClosedSkeleton12 v := by
  rw [cov722] at hv
  simp only [bucket722,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k722_0
  · exact hv.symm ▸ k722_1
  · exact hv.symm ▸ k722_2
  · exact hv.symm ▸ k722_3
  · exact hv.symm ▸ k722_4
  · exact hv.symm ▸ k722_5
  · exact hv.symm ▸ k722_6
  · exact hv.symm ▸ k722_7
  · exact hv.symm ▸ k722_8
  · exact hv.symm ▸ k722_9
#print axioms close722
end AK3.Cost13.Batch
