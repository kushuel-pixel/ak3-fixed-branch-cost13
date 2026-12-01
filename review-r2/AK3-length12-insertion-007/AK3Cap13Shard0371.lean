import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix371 : List Int := [6,-1,6,1,-6,1]
private def w371_0 : List Int := [-6,-1,6,-1,-1,-1,6,-1,6,1,-6,1]
private theorem k371_0 : ClosedSkeleton12 w371_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w371_1 : List Int := [1,-6,-6,-6,-1,-1,6,-1,6,1,-6,1]
private theorem k371_1 : ClosedSkeleton12 w371_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w371_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w371_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w371_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w371_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w371_1 28 (by decide +kernel))
private def w371_2 : List Int := [1,6,6,6,-1,-1,6,-1,6,1,-6,1]
private theorem k371_2 : ClosedSkeleton12 w371_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w371_3 : List Int := [6,-1,-1,-1,-6,-1,6,-1,6,1,-6,1]
private theorem k371_3 : ClosedSkeleton12 w371_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w371_4 : List Int := [6,1,1,1,-6,-1,6,-1,6,1,-6,1]
private theorem k371_4 : ClosedSkeleton12 w371_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w371_5 : List Int := [-1,-6,1,-6,-6,-1,6,-1,6,1,-6,1]
private theorem k371_5 : ClosedSkeleton12 w371_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w371_6 : List Int := [-6,-1,-1,-1,6,-1,6,-1,6,1,-6,1]
private theorem k371_6 : ClosedSkeleton12 w371_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w371_7 : List Int := [-6,1,1,1,6,-1,6,-1,6,1,-6,1]
private theorem k371_7 : ClosedSkeleton12 w371_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w371_8 : List Int := [1,1,-6,1,6,-1,6,-1,6,1,-6,1]
private theorem k371_8 : ClosedSkeleton12 w371_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w371_9 : List Int := [-6,-1,6,1,1,1,6,-1,6,1,-6,1]
private theorem k371_9 : ClosedSkeleton12 w371_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w371_10 : List Int := [1,-6,-1,-6,-6,1,6,-1,6,1,-6,1]
private theorem k371_10 : ClosedSkeleton12 w371_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w371_11 : List Int := [1,-6,1,-6,-6,1,6,-1,6,1,-6,1]
private theorem k371_11 : ClosedSkeleton12 w371_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w371_12 : List Int := [-1,-1,-6,-1,6,1,6,-1,6,1,-6,1]
private theorem k371_12 : ClosedSkeleton12 w371_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w371_13 : List Int := [-1,-1,-6,1,6,1,6,-1,6,1,-6,1]
private theorem k371_13 : ClosedSkeleton12 w371_13 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w371_13 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w371_13 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w371_13 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w371_13 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w371_13 28 (by decide +kernel))
private def w371_14 : List Int := [-6,-6,-6,-6,-1,6,6,-1,6,1,-6,1]
private theorem k371_14 : ClosedSkeleton12 w371_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket371 : List (List Int) := [w371_0,w371_1,w371_2,w371_3,w371_4,w371_5,w371_6,w371_7,w371_8,w371_9,w371_10,w371_11,w371_12,w371_13,w371_14]
private theorem cov371 : dfaShardWords suffix371 6 = bucket371 := by decide +kernel
theorem close371 (v : List Int) (hv : v ∈ dfaShardWords suffix371 6) : ClosedSkeleton12 v := by
  rw [cov371] at hv
  simp only [bucket371,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k371_0
  · exact hv.symm ▸ k371_1
  · exact hv.symm ▸ k371_2
  · exact hv.symm ▸ k371_3
  · exact hv.symm ▸ k371_4
  · exact hv.symm ▸ k371_5
  · exact hv.symm ▸ k371_6
  · exact hv.symm ▸ k371_7
  · exact hv.symm ▸ k371_8
  · exact hv.symm ▸ k371_9
  · exact hv.symm ▸ k371_10
  · exact hv.symm ▸ k371_11
  · exact hv.symm ▸ k371_12
  · exact hv.symm ▸ k371_13
  · exact hv.symm ▸ k371_14
#print axioms close371
end AK3.Cost13.Batch
