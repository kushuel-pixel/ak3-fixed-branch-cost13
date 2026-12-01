import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix424 : List Int := [-6,-1,6,-1,6,1]
private def w424_0 : List Int := [6,1,-6,-1,-1,-1,-6,-1,6,-1,6,1]
private theorem k424_0 : ClosedSkeleton12 w424_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w424_1 : List Int := [6,6,1,-6,-1,-1,-6,-1,6,-1,6,1]
private theorem k424_1 : ClosedSkeleton12 w424_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w424_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w424_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w424_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w424_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w424_1 28 (by decide +kernel))
private def w424_2 : List Int := [1,1,6,-1,-6,-1,-6,-1,6,-1,6,1]
private theorem k424_2 : ClosedSkeleton12 w424_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w424_3 : List Int := [1,6,-1,-6,-6,-1,-6,-1,6,-1,6,1]
private theorem k424_3 : ClosedSkeleton12 w424_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w424_4 : List Int := [-1,-1,6,-1,6,-1,-6,-1,6,-1,6,1]
private theorem k424_4 : ClosedSkeleton12 w424_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w424_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w424_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w424_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w424_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w424_4 28 (by decide +kernel))
private def w424_5 : List Int := [-1,6,-1,6,6,-1,-6,-1,6,-1,6,1]
private theorem k424_5 : ClosedSkeleton12 w424_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w424_6 : List Int := [6,1,-6,1,1,1,-6,-1,6,-1,6,1]
private theorem k424_6 : ClosedSkeleton12 w424_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w424_7 : List Int := [1,1,-6,-1,-6,1,-6,-1,6,-1,6,1]
private theorem k424_7 : ClosedSkeleton12 w424_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w424_8 : List Int := [-1,-6,-1,6,6,1,-6,-1,6,-1,6,1]
private theorem k424_8 : ClosedSkeleton12 w424_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w424_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w424_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w424_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w424_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w424_8 28 (by decide +kernel))
private def w424_9 : List Int := [6,1,1,-6,-1,-6,-6,-1,6,-1,6,1]
private theorem k424_9 : ClosedSkeleton12 w424_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w424_10 : List Int := [6,1,1,6,-1,-6,-6,-1,6,-1,6,1]
private theorem k424_10 : ClosedSkeleton12 w424_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w424_11 : List Int := [6,6,6,6,1,-6,-6,-1,6,-1,6,1]
private theorem k424_11 : ClosedSkeleton12 w424_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w424_12 : List Int := [1,6,-1,-1,-6,-6,-6,-1,6,-1,6,1]
private theorem k424_12 : ClosedSkeleton12 w424_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w424_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w424_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w424_12 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w424_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w424_12 28 (by decide +kernel))
def bucket424 : List (List Int) := [w424_0,w424_1,w424_2,w424_3,w424_4,w424_5,w424_6,w424_7,w424_8,w424_9,w424_10,w424_11,w424_12]
private theorem cov424 : dfaShardWords suffix424 6 = bucket424 := by decide +kernel
theorem close424 (v : List Int) (hv : v ∈ dfaShardWords suffix424 6) : ClosedSkeleton12 v := by
  rw [cov424] at hv
  simp only [bucket424,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k424_0
  · exact hv.symm ▸ k424_1
  · exact hv.symm ▸ k424_2
  · exact hv.symm ▸ k424_3
  · exact hv.symm ▸ k424_4
  · exact hv.symm ▸ k424_5
  · exact hv.symm ▸ k424_6
  · exact hv.symm ▸ k424_7
  · exact hv.symm ▸ k424_8
  · exact hv.symm ▸ k424_9
  · exact hv.symm ▸ k424_10
  · exact hv.symm ▸ k424_11
  · exact hv.symm ▸ k424_12
#print axioms close424
end AK3.Cost13.Batch
