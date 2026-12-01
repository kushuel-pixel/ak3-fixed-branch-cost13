import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix754 : List Int := [1,6,6,-1,-1,6]
private def w754_0 : List Int := [-6,-1,-1,6,1,1,1,6,6,-1,-1,6]
private theorem k754_0 : ClosedSkeleton12 w754_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w754_1 : List Int := [6,1,-6,-1,-6,1,1,6,6,-1,-1,6]
private theorem k754_1 : ClosedSkeleton12 w754_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w754_2 : List Int := [6,6,1,-6,-6,1,1,6,6,-1,-1,6]
private theorem k754_2 : ClosedSkeleton12 w754_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w754_3 : List Int := [-1,-6,1,1,6,1,1,6,6,-1,-1,6]
private theorem k754_3 : ClosedSkeleton12 w754_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w754_4 : List Int := [1,6,1,6,-1,-6,1,6,6,-1,-1,6]
private theorem k754_4 : ClosedSkeleton12 w754_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w754_5 : List Int := [6,1,6,6,-1,-6,1,6,6,-1,-1,6]
private theorem k754_5 : ClosedSkeleton12 w754_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w754_6 : List Int := [-1,6,-1,-6,1,-6,1,6,6,-1,-1,6]
private theorem k754_6 : ClosedSkeleton12 w754_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w754_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w754_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w754_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w754_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w754_6 28 (by decide +kernel))
private def w754_7 : List Int := [1,6,-1,6,1,-6,1,6,6,-1,-1,6]
private theorem k754_7 : ClosedSkeleton12 w754_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w754_8 : List Int := [6,6,-1,-1,-6,-6,1,6,6,-1,-1,6]
private theorem k754_8 : ClosedSkeleton12 w754_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w754_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w754_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w754_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w754_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w754_8 28 (by decide +kernel))
private def w754_9 : List Int := [-1,6,6,-1,-6,-6,1,6,6,-1,-1,6]
private theorem k754_9 : ClosedSkeleton12 w754_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w754_10 : List Int := [-6,1,1,1,1,6,1,6,6,-1,-1,6]
private theorem k754_10 : ClosedSkeleton12 w754_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w754_11 : List Int := [1,1,-6,1,1,6,1,6,6,-1,-1,6]
private theorem k754_11 : ClosedSkeleton12 w754_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w754_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w754_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w754_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w754_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w754_11 28 (by decide +kernel))
def bucket754 : List (List Int) := [w754_0,w754_1,w754_2,w754_3,w754_4,w754_5,w754_6,w754_7,w754_8,w754_9,w754_10,w754_11]
private theorem cov754 : dfaShardWords suffix754 6 = bucket754 := by decide +kernel
theorem close754 (v : List Int) (hv : v ∈ dfaShardWords suffix754 6) : ClosedSkeleton12 v := by
  rw [cov754] at hv
  simp only [bucket754,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k754_0
  · exact hv.symm ▸ k754_1
  · exact hv.symm ▸ k754_2
  · exact hv.symm ▸ k754_3
  · exact hv.symm ▸ k754_4
  · exact hv.symm ▸ k754_5
  · exact hv.symm ▸ k754_6
  · exact hv.symm ▸ k754_7
  · exact hv.symm ▸ k754_8
  · exact hv.symm ▸ k754_9
  · exact hv.symm ▸ k754_10
  · exact hv.symm ▸ k754_11
#print axioms close754
end AK3.Cost13.Batch
