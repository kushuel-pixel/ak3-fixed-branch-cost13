import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix794 : List Int := [6,1,1,6,-1,6]
private def w794_0 : List Int := [-6,-1,-1,-6,-1,-1,6,1,1,6,-1,6]
private theorem k794_0 : ClosedSkeleton12 w794_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w794_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w794_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w794_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w794_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w794_0 28 (by decide +kernel))
private def w794_1 : List Int := [-6,-1,-6,-1,-6,-1,6,1,1,6,-1,6]
private theorem k794_1 : ClosedSkeleton12 w794_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w794_2 : List Int := [-1,6,1,1,-6,-1,6,1,1,6,-1,6]
private theorem k794_2 : ClosedSkeleton12 w794_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w794_3 : List Int := [1,6,1,1,6,-1,6,1,1,6,-1,6]
private theorem k794_3 : ClosedSkeleton12 w794_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w794_4 : List Int := [6,1,6,1,6,-1,6,1,1,6,-1,6]
private theorem k794_4 : ClosedSkeleton12 w794_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w794_5 : List Int := [-1,-6,1,1,-6,1,6,1,1,6,-1,6]
private theorem k794_5 : ClosedSkeleton12 w794_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w794_6 : List Int := [-6,1,6,-1,6,1,6,1,1,6,-1,6]
private theorem k794_6 : ClosedSkeleton12 w794_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w794_7 : List Int := [-6,1,6,1,6,1,6,1,1,6,-1,6]
private theorem k794_7 : ClosedSkeleton12 w794_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w794_8 : List Int := [6,6,1,6,6,1,6,1,1,6,-1,6]
private theorem k794_8 : ClosedSkeleton12 w794_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w794_9 : List Int := [-1,-1,6,-1,-1,6,6,1,1,6,-1,6]
private theorem k794_9 : ClosedSkeleton12 w794_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w794_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w794_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w794_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w794_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w794_9 28 (by decide +kernel))
private def w794_10 : List Int := [-1,6,-1,6,-1,6,6,1,1,6,-1,6]
private theorem k794_10 : ClosedSkeleton12 w794_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w794_11 : List Int := [1,-6,-1,-6,1,6,6,1,1,6,-1,6]
private theorem k794_11 : ClosedSkeleton12 w794_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w794_12 : List Int := [1,-6,1,-6,1,6,6,1,1,6,-1,6]
private theorem k794_12 : ClosedSkeleton12 w794_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w794_13 : List Int := [-6,-6,-1,-1,6,6,6,1,1,6,-1,6]
private theorem k794_13 : ClosedSkeleton12 w794_13 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w794_13 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w794_13 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w794_13 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w794_13 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w794_13 28 (by decide +kernel))
def bucket794 : List (List Int) := [w794_0,w794_1,w794_2,w794_3,w794_4,w794_5,w794_6,w794_7,w794_8,w794_9,w794_10,w794_11,w794_12,w794_13]
private theorem cov794 : dfaShardWords suffix794 6 = bucket794 := by decide +kernel
theorem close794 (v : List Int) (hv : v ∈ dfaShardWords suffix794 6) : ClosedSkeleton12 v := by
  rw [cov794] at hv
  simp only [bucket794,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k794_0
  · exact hv.symm ▸ k794_1
  · exact hv.symm ▸ k794_2
  · exact hv.symm ▸ k794_3
  · exact hv.symm ▸ k794_4
  · exact hv.symm ▸ k794_5
  · exact hv.symm ▸ k794_6
  · exact hv.symm ▸ k794_7
  · exact hv.symm ▸ k794_8
  · exact hv.symm ▸ k794_9
  · exact hv.symm ▸ k794_10
  · exact hv.symm ▸ k794_11
  · exact hv.symm ▸ k794_12
  · exact hv.symm ▸ k794_13
#print axioms close794
end AK3.Cost13.Batch
