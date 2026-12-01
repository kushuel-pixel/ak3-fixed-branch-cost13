import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix468 : List Int := [1,1,1,6,6,1]
private def w468_0 : List Int := [-6,-6,1,6,1,1,1,1,1,6,6,1]
private theorem k468_0 : ClosedSkeleton12 w468_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w468_1 : List Int := [-1,6,-1,-6,-6,1,1,1,1,6,6,1]
private theorem k468_1 : ClosedSkeleton12 w468_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w468_2 : List Int := [1,1,6,-1,6,1,1,1,1,6,6,1]
private theorem k468_2 : ClosedSkeleton12 w468_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w468_3 : List Int := [1,6,6,-1,-1,-6,1,1,1,6,6,1]
private theorem k468_3 : ClosedSkeleton12 w468_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w468_4 : List Int := [-1,-1,6,6,-1,-6,1,1,1,6,6,1]
private theorem k468_4 : ClosedSkeleton12 w468_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w468_5 : List Int := [1,6,6,1,1,-6,1,1,1,6,6,1]
private theorem k468_5 : ClosedSkeleton12 w468_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w468_6 : List Int := [-1,-1,6,6,1,-6,1,1,1,6,6,1]
private theorem k468_6 : ClosedSkeleton12 w468_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w468_7 : List Int := [-6,-1,6,-1,-6,-6,1,1,1,6,6,1]
private theorem k468_7 : ClosedSkeleton12 w468_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w468_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w468_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w468_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w468_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w468_7 28 (by decide +kernel))
private def w468_8 : List Int := [1,-6,-6,-6,-6,-6,1,1,1,6,6,1]
private theorem k468_8 : ClosedSkeleton12 w468_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w468_9 : List Int := [-1,-1,-1,-1,-1,6,1,1,1,6,6,1]
private theorem k468_9 : ClosedSkeleton12 w468_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w468_10 : List Int := [-6,1,1,6,-1,6,1,1,1,6,6,1]
private theorem k468_10 : ClosedSkeleton12 w468_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w468_11 : List Int := [1,-6,-1,-1,6,6,1,1,1,6,6,1]
private theorem k468_11 : ClosedSkeleton12 w468_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w468_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w468_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w468_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w468_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w468_11 28 (by decide +kernel))
private def w468_12 : List Int := [1,-6,1,1,6,6,1,1,1,6,6,1]
private theorem k468_12 : ClosedSkeleton12 w468_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket468 : List (List Int) := [w468_0,w468_1,w468_2,w468_3,w468_4,w468_5,w468_6,w468_7,w468_8,w468_9,w468_10,w468_11,w468_12]
private theorem cov468 : dfaShardWords suffix468 6 = bucket468 := by decide +kernel
theorem close468 (v : List Int) (hv : v ∈ dfaShardWords suffix468 6) : ClosedSkeleton12 v := by
  rw [cov468] at hv
  simp only [bucket468,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k468_0
  · exact hv.symm ▸ k468_1
  · exact hv.symm ▸ k468_2
  · exact hv.symm ▸ k468_3
  · exact hv.symm ▸ k468_4
  · exact hv.symm ▸ k468_5
  · exact hv.symm ▸ k468_6
  · exact hv.symm ▸ k468_7
  · exact hv.symm ▸ k468_8
  · exact hv.symm ▸ k468_9
  · exact hv.symm ▸ k468_10
  · exact hv.symm ▸ k468_11
  · exact hv.symm ▸ k468_12
#print axioms close468
end AK3.Cost13.Batch
