import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix266 : List Int := [6,1,6,1,1,1]
private def w266_0 : List Int := [6,-1,-6,-1,-6,-1,6,1,6,1,1,1]
private theorem k266_0 : ClosedSkeleton12 w266_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w266_1 : List Int := [6,-1,6,-1,-6,-1,6,1,6,1,1,1]
private theorem k266_1 : ClosedSkeleton12 w266_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w266_2 : List Int := [1,6,-1,-1,6,-1,6,1,6,1,1,1]
private theorem k266_2 : ClosedSkeleton12 w266_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w266_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w266_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w266_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w266_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w266_2 28 (by decide +kernel))
private def w266_3 : List Int := [-6,-6,1,6,6,-1,6,1,6,1,1,1]
private theorem k266_3 : ClosedSkeleton12 w266_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w266_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w266_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w266_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w266_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w266_3 28 (by decide +kernel))
private def w266_4 : List Int := [6,-1,-1,-6,1,1,6,1,6,1,1,1]
private theorem k266_4 : ClosedSkeleton12 w266_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w266_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w266_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w266_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w266_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w266_4 28 (by decide +kernel))
private def w266_5 : List Int := [-6,-1,-6,-1,-6,1,6,1,6,1,1,1]
private theorem k266_5 : ClosedSkeleton12 w266_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w266_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w266_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w266_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w266_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w266_5 28 (by decide +kernel))
private def w266_6 : List Int := [-1,6,1,1,-6,1,6,1,6,1,1,1]
private theorem k266_6 : ClosedSkeleton12 w266_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w266_7 : List Int := [1,6,1,1,6,1,6,1,6,1,1,1]
private theorem k266_7 : ClosedSkeleton12 w266_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w266_8 : List Int := [6,1,6,1,6,1,6,1,6,1,1,1]
private theorem k266_8 : ClosedSkeleton12 w266_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w266_9 : List Int := [-6,1,-6,-6,-1,6,6,1,6,1,1,1]
private theorem k266_9 : ClosedSkeleton12 w266_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w266_10 : List Int := [-1,-6,-1,6,-1,6,6,1,6,1,1,1]
private theorem k266_10 : ClosedSkeleton12 w266_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w266_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w266_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w266_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w266_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w266_10 28 (by decide +kernel))
private def w266_11 : List Int := [-6,1,-6,-6,1,6,6,1,6,1,1,1]
private theorem k266_11 : ClosedSkeleton12 w266_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w266_12 : List Int := [-1,-6,-1,6,1,6,6,1,6,1,1,1]
private theorem k266_12 : ClosedSkeleton12 w266_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w266_13 : List Int := [6,6,-1,-1,6,6,6,1,6,1,1,1]
private theorem k266_13 : ClosedSkeleton12 w266_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w266_14 : List Int := [-1,6,6,-1,6,6,6,1,6,1,1,1]
private theorem k266_14 : ClosedSkeleton12 w266_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket266 : List (List Int) := [w266_0,w266_1,w266_2,w266_3,w266_4,w266_5,w266_6,w266_7,w266_8,w266_9,w266_10,w266_11,w266_12,w266_13,w266_14]
private theorem cov266 : dfaShardWords suffix266 6 = bucket266 := by decide +kernel
theorem close266 (v : List Int) (hv : v ∈ dfaShardWords suffix266 6) : ClosedSkeleton12 v := by
  rw [cov266] at hv
  simp only [bucket266,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k266_0
  · exact hv.symm ▸ k266_1
  · exact hv.symm ▸ k266_2
  · exact hv.symm ▸ k266_3
  · exact hv.symm ▸ k266_4
  · exact hv.symm ▸ k266_5
  · exact hv.symm ▸ k266_6
  · exact hv.symm ▸ k266_7
  · exact hv.symm ▸ k266_8
  · exact hv.symm ▸ k266_9
  · exact hv.symm ▸ k266_10
  · exact hv.symm ▸ k266_11
  · exact hv.symm ▸ k266_12
  · exact hv.symm ▸ k266_13
  · exact hv.symm ▸ k266_14
#print axioms close266
end AK3.Cost13.Batch
