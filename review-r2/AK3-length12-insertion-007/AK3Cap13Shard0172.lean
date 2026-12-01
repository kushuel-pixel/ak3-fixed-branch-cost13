import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix172 : List Int := [-6,-1,-6,-1,6,-1]
private def w172_0 : List Int := [-6,1,-6,-1,-1,-1,-6,-1,-6,-1,6,-1]
private theorem k172_0 : ClosedSkeleton12 w172_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w172_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w172_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w172_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w172_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w172_0 28 (by decide +kernel))
private def w172_1 : List Int := [1,6,1,-6,-6,-1,-6,-1,-6,-1,6,-1]
private theorem k172_1 : ClosedSkeleton12 w172_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w172_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w172_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w172_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w172_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w172_1 28 (by decide +kernel))
private def w172_2 : List Int := [-1,-1,6,1,6,-1,-6,-1,-6,-1,6,-1]
private theorem k172_2 : ClosedSkeleton12 w172_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w172_3 : List Int := [-6,1,-6,1,1,1,-6,-1,-6,-1,6,-1]
private theorem k172_3 : ClosedSkeleton12 w172_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w172_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w172_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w172_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w172_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w172_3 28 (by decide +kernel))
private def w172_4 : List Int := [-6,-6,1,-6,1,1,-6,-1,-6,-1,6,-1]
private theorem k172_4 : ClosedSkeleton12 w172_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w172_5 : List Int := [1,1,6,-1,-6,1,-6,-1,-6,-1,6,-1]
private theorem k172_5 : ClosedSkeleton12 w172_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w172_6 : List Int := [1,6,-1,-6,-6,1,-6,-1,-6,-1,6,-1]
private theorem k172_6 : ClosedSkeleton12 w172_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w172_7 : List Int := [-1,-1,6,-1,6,1,-6,-1,-6,-1,6,-1]
private theorem k172_7 : ClosedSkeleton12 w172_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w172_8 : List Int := [-1,6,-1,6,6,1,-6,-1,-6,-1,6,-1]
private theorem k172_8 : ClosedSkeleton12 w172_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w172_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w172_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w172_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w172_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w172_8 28 (by decide +kernel))
private def w172_9 : List Int := [1,1,6,6,-1,-6,-6,-1,-6,-1,6,-1]
private theorem k172_9 : ClosedSkeleton12 w172_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w172_10 : List Int := [-1,6,6,1,1,-6,-6,-1,-6,-1,6,-1]
private theorem k172_10 : ClosedSkeleton12 w172_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w172_11 : List Int := [-6,-6,-6,-6,1,-6,-6,-1,-6,-1,6,-1]
private theorem k172_11 : ClosedSkeleton12 w172_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w172_12 : List Int := [-6,1,6,-1,-6,-6,-6,-1,-6,-1,6,-1]
private theorem k172_12 : ClosedSkeleton12 w172_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w172_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w172_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w172_12 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w172_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w172_12 28 (by decide +kernel))
private def w172_13 : List Int := [-6,1,6,1,-6,-6,-6,-1,-6,-1,6,-1]
private theorem k172_13 : ClosedSkeleton12 w172_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket172 : List (List Int) := [w172_0,w172_1,w172_2,w172_3,w172_4,w172_5,w172_6,w172_7,w172_8,w172_9,w172_10,w172_11,w172_12,w172_13]
private theorem cov172 : dfaShardWords suffix172 6 = bucket172 := by decide +kernel
theorem close172 (v : List Int) (hv : v ∈ dfaShardWords suffix172 6) : ClosedSkeleton12 v := by
  rw [cov172] at hv
  simp only [bucket172,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k172_0
  · exact hv.symm ▸ k172_1
  · exact hv.symm ▸ k172_2
  · exact hv.symm ▸ k172_3
  · exact hv.symm ▸ k172_4
  · exact hv.symm ▸ k172_5
  · exact hv.symm ▸ k172_6
  · exact hv.symm ▸ k172_7
  · exact hv.symm ▸ k172_8
  · exact hv.symm ▸ k172_9
  · exact hv.symm ▸ k172_10
  · exact hv.symm ▸ k172_11
  · exact hv.symm ▸ k172_12
  · exact hv.symm ▸ k172_13
#print axioms close172
end AK3.Cost13.Batch
