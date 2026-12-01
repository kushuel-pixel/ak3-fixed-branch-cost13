import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix512 : List Int := [6,6,6,-1,-1,-6]
private def w512_0 : List Int := [-1,6,-1,-1,-1,-1,6,6,6,-1,-1,-6]
private theorem k512_0 : ClosedSkeleton12 w512_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w512_1 : List Int := [-6,-6,-6,-1,6,-1,6,6,6,-1,-1,-6]
private theorem k512_1 : ClosedSkeleton12 w512_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w512_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w512_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w512_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w512_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w512_1 28 (by decide +kernel))
private def w512_2 : List Int := [6,6,6,-1,6,-1,6,6,6,-1,-1,-6]
private theorem k512_2 : ClosedSkeleton12 w512_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w512_3 : List Int := [6,6,-1,-6,1,1,6,6,6,-1,-1,-6]
private theorem k512_3 : ClosedSkeleton12 w512_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w512_4 : List Int := [1,1,6,1,-6,1,6,6,6,-1,-1,-6]
private theorem k512_4 : ClosedSkeleton12 w512_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w512_5 : List Int := [-1,6,1,-6,-6,1,6,6,6,-1,-1,-6]
private theorem k512_5 : ClosedSkeleton12 w512_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w512_6 : List Int := [1,1,6,1,6,1,6,6,6,-1,-1,-6]
private theorem k512_6 : ClosedSkeleton12 w512_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w512_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w512_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w512_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w512_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w512_6 28 (by decide +kernel))
private def w512_7 : List Int := [-1,6,1,6,6,1,6,6,6,-1,-1,-6]
private theorem k512_7 : ClosedSkeleton12 w512_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w512_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w512_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w512_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w512_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w512_7 28 (by decide +kernel))
private def w512_8 : List Int := [-6,-1,-1,-6,-1,6,6,6,6,-1,-1,-6]
private theorem k512_8 : ClosedSkeleton12 w512_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w512_9 : List Int := [6,-1,-1,-6,1,6,6,6,6,-1,-1,-6]
private theorem k512_9 : ClosedSkeleton12 w512_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w512_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w512_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w512_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w512_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w512_9 28 (by decide +kernel))
private def w512_10 : List Int := [1,6,1,1,6,6,6,6,6,-1,-1,-6]
private theorem k512_10 : ClosedSkeleton12 w512_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w512_11 : List Int := [6,1,6,1,6,6,6,6,6,-1,-1,-6]
private theorem k512_11 : ClosedSkeleton12 w512_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket512 : List (List Int) := [w512_0,w512_1,w512_2,w512_3,w512_4,w512_5,w512_6,w512_7,w512_8,w512_9,w512_10,w512_11]
private theorem cov512 : dfaShardWords suffix512 6 = bucket512 := by decide +kernel
theorem close512 (v : List Int) (hv : v ∈ dfaShardWords suffix512 6) : ClosedSkeleton12 v := by
  rw [cov512] at hv
  simp only [bucket512,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k512_0
  · exact hv.symm ▸ k512_1
  · exact hv.symm ▸ k512_2
  · exact hv.symm ▸ k512_3
  · exact hv.symm ▸ k512_4
  · exact hv.symm ▸ k512_5
  · exact hv.symm ▸ k512_6
  · exact hv.symm ▸ k512_7
  · exact hv.symm ▸ k512_8
  · exact hv.symm ▸ k512_9
  · exact hv.symm ▸ k512_10
  · exact hv.symm ▸ k512_11
#print axioms close512
end AK3.Cost13.Batch
