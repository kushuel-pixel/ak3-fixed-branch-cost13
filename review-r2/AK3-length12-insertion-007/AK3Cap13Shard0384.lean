import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix384 : List Int := [-1,6,-1,-6,-6,1]
private def w384_0 : List Int := [-1,-1,-6,-6,-1,-1,-1,6,-1,-6,-6,1]
private theorem k384_0 : ClosedSkeleton12 w384_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w384_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w384_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w384_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w384_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w384_0 28 (by decide +kernel))
private def w384_1 : List Int := [-6,1,-6,-1,-6,-1,-1,6,-1,-6,-6,1]
private theorem k384_1 : ClosedSkeleton12 w384_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w384_2 : List Int := [6,1,-6,1,-6,-1,-1,6,-1,-6,-6,1]
private theorem k384_2 : ClosedSkeleton12 w384_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w384_3 : List Int := [-6,-1,-6,-1,6,-1,-1,6,-1,-6,-6,1]
private theorem k384_3 : ClosedSkeleton12 w384_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w384_4 : List Int := [-1,6,1,1,6,-1,-1,6,-1,-6,-6,1]
private theorem k384_4 : ClosedSkeleton12 w384_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w384_5 : List Int := [-1,6,-1,-6,-1,-6,-1,6,-1,-6,-6,1]
private theorem k384_5 : ClosedSkeleton12 w384_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w384_6 : List Int := [1,6,-1,6,-1,-6,-1,6,-1,-6,-6,1]
private theorem k384_6 : ClosedSkeleton12 w384_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w384_7 : List Int := [-1,-6,-1,-6,1,-6,-1,6,-1,-6,-6,1]
private theorem k384_7 : ClosedSkeleton12 w384_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w384_8 : List Int := [-6,1,6,6,1,-6,-1,6,-1,-6,-6,1]
private theorem k384_8 : ClosedSkeleton12 w384_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w384_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w384_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w384_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w384_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w384_8 28 (by decide +kernel))
private def w384_9 : List Int := [-6,-6,-1,-1,-6,-6,-1,6,-1,-6,-6,1]
private theorem k384_9 : ClosedSkeleton12 w384_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w384_10 : List Int := [6,-1,-6,-6,-1,6,-1,6,-1,-6,-6,1]
private theorem k384_10 : ClosedSkeleton12 w384_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w384_11 : List Int := [6,-1,6,6,-1,6,-1,6,-1,-6,-6,1]
private theorem k384_11 : ClosedSkeleton12 w384_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w384_12 : List Int := [6,1,1,1,1,6,-1,6,-1,-6,-6,1]
private theorem k384_12 : ClosedSkeleton12 w384_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w384_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w384_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w384_12 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w384_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w384_12 28 (by decide +kernel))
private def w384_13 : List Int := [-1,-6,1,-6,1,6,-1,6,-1,-6,-6,1]
private theorem k384_13 : ClosedSkeleton12 w384_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket384 : List (List Int) := [w384_0,w384_1,w384_2,w384_3,w384_4,w384_5,w384_6,w384_7,w384_8,w384_9,w384_10,w384_11,w384_12,w384_13]
private theorem cov384 : dfaShardWords suffix384 6 = bucket384 := by decide +kernel
theorem close384 (v : List Int) (hv : v ∈ dfaShardWords suffix384 6) : ClosedSkeleton12 v := by
  rw [cov384] at hv
  simp only [bucket384,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k384_0
  · exact hv.symm ▸ k384_1
  · exact hv.symm ▸ k384_2
  · exact hv.symm ▸ k384_3
  · exact hv.symm ▸ k384_4
  · exact hv.symm ▸ k384_5
  · exact hv.symm ▸ k384_6
  · exact hv.symm ▸ k384_7
  · exact hv.symm ▸ k384_8
  · exact hv.symm ▸ k384_9
  · exact hv.symm ▸ k384_10
  · exact hv.symm ▸ k384_11
  · exact hv.symm ▸ k384_12
  · exact hv.symm ▸ k384_13
#print axioms close384
end AK3.Cost13.Batch
