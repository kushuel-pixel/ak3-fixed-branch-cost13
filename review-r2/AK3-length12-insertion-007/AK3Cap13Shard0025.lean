import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix25 : List Int := [1,6,6,-1,-1,-1]
private def w25_0 : List Int := [6,6,-1,-6,1,1,1,6,6,-1,-1,-1]
private theorem k25_0 : ClosedSkeleton12 w25_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w25_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w25_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w25_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w25_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w25_0 28 (by decide +kernel))
private def w25_1 : List Int := [1,1,6,1,-6,1,1,6,6,-1,-1,-1]
private theorem k25_1 : ClosedSkeleton12 w25_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w25_2 : List Int := [-1,6,1,-6,-6,1,1,6,6,-1,-1,-1]
private theorem k25_2 : ClosedSkeleton12 w25_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w25_3 : List Int := [1,1,6,1,6,1,1,6,6,-1,-1,-1]
private theorem k25_3 : ClosedSkeleton12 w25_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w25_4 : List Int := [-1,6,1,6,6,1,1,6,6,-1,-1,-1]
private theorem k25_4 : ClosedSkeleton12 w25_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w25_5 : List Int := [-1,-1,-6,-6,-1,-6,1,6,6,-1,-1,-1]
private theorem k25_5 : ClosedSkeleton12 w25_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w25_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w25_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w25_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w25_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w25_5 28 (by decide +kernel))
private def w25_6 : List Int := [1,-6,-6,1,1,-6,1,6,6,-1,-1,-1]
private theorem k25_6 : ClosedSkeleton12 w25_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w25_7 : List Int := [6,-1,-1,6,1,-6,1,6,6,-1,-1,-1]
private theorem k25_7 : ClosedSkeleton12 w25_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w25_8 : List Int := [-6,1,-6,-1,-6,-6,1,6,6,-1,-1,-1]
private theorem k25_8 : ClosedSkeleton12 w25_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w25_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w25_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w25_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w25_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w25_8 28 (by decide +kernel))
private def w25_9 : List Int := [6,1,-6,1,-6,-6,1,6,6,-1,-1,-1]
private theorem k25_9 : ClosedSkeleton12 w25_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w25_10 : List Int := [-6,-1,-1,-6,-1,6,1,6,6,-1,-1,-1]
private theorem k25_10 : ClosedSkeleton12 w25_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w25_11 : List Int := [6,-1,-1,-6,1,6,1,6,6,-1,-1,-1]
private theorem k25_11 : ClosedSkeleton12 w25_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w25_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w25_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w25_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w25_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w25_11 28 (by decide +kernel))
private def w25_12 : List Int := [1,6,1,1,6,6,1,6,6,-1,-1,-1]
private theorem k25_12 : ClosedSkeleton12 w25_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w25_13 : List Int := [6,1,6,1,6,6,1,6,6,-1,-1,-1]
private theorem k25_13 : ClosedSkeleton12 w25_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket25 : List (List Int) := [w25_0,w25_1,w25_2,w25_3,w25_4,w25_5,w25_6,w25_7,w25_8,w25_9,w25_10,w25_11,w25_12,w25_13]
private theorem cov25 : dfaShardWords suffix25 6 = bucket25 := by decide +kernel
theorem close25 (v : List Int) (hv : v ∈ dfaShardWords suffix25 6) : ClosedSkeleton12 v := by
  rw [cov25] at hv
  simp only [bucket25,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k25_0
  · exact hv.symm ▸ k25_1
  · exact hv.symm ▸ k25_2
  · exact hv.symm ▸ k25_3
  · exact hv.symm ▸ k25_4
  · exact hv.symm ▸ k25_5
  · exact hv.symm ▸ k25_6
  · exact hv.symm ▸ k25_7
  · exact hv.symm ▸ k25_8
  · exact hv.symm ▸ k25_9
  · exact hv.symm ▸ k25_10
  · exact hv.symm ▸ k25_11
  · exact hv.symm ▸ k25_12
  · exact hv.symm ▸ k25_13
#print axioms close25
end AK3.Cost13.Batch
