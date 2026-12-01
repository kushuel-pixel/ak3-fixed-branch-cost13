import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix45 : List Int := [-1,-1,-6,-6,-1,-1]
private def w45_0 : List Int := [1,-6,-1,-1,-1,-1,-1,-1,-6,-6,-1,-1]
private theorem k45_0 : ClosedSkeleton12 w45_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w45_1 : List Int := [-6,-6,-6,1,-6,-1,-1,-1,-6,-6,-1,-1]
private theorem k45_1 : ClosedSkeleton12 w45_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w45_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w45_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w45_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w45_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w45_1 28 (by decide +kernel))
private def w45_2 : List Int := [6,6,6,1,-6,-1,-1,-1,-6,-6,-1,-1]
private theorem k45_2 : ClosedSkeleton12 w45_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w45_3 : List Int := [-1,-1,-1,-1,-1,-6,-1,-1,-6,-6,-1,-1]
private theorem k45_3 : ClosedSkeleton12 w45_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w45_4 : List Int := [-6,1,1,6,-1,-6,-1,-1,-6,-6,-1,-1]
private theorem k45_4 : ClosedSkeleton12 w45_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w45_5 : List Int := [6,1,6,-1,-6,-6,-1,-1,-6,-6,-1,-1]
private theorem k45_5 : ClosedSkeleton12 w45_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w45_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w45_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w45_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w45_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w45_5 28 (by decide +kernel))
private def w45_6 : List Int := [6,-1,-1,6,-1,6,-1,-1,-6,-6,-1,-1]
private theorem k45_6 : ClosedSkeleton12 w45_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w45_7 : List Int := [-6,-1,6,-1,6,6,-1,-1,-6,-6,-1,-1]
private theorem k45_7 : ClosedSkeleton12 w45_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w45_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w45_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w45_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w45_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w45_7 28 (by decide +kernel))
private def w45_8 : List Int := [1,6,6,6,6,6,-1,-1,-6,-6,-1,-1]
private theorem k45_8 : ClosedSkeleton12 w45_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w45_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w45_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w45_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w45_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w45_8 28 (by decide +kernel))
def bucket45 : List (List Int) := [w45_0,w45_1,w45_2,w45_3,w45_4,w45_5,w45_6,w45_7,w45_8]
private theorem cov45 : dfaShardWords suffix45 6 = bucket45 := by decide +kernel
theorem close45 (v : List Int) (hv : v ∈ dfaShardWords suffix45 6) : ClosedSkeleton12 v := by
  rw [cov45] at hv
  simp only [bucket45,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k45_0
  · exact hv.symm ▸ k45_1
  · exact hv.symm ▸ k45_2
  · exact hv.symm ▸ k45_3
  · exact hv.symm ▸ k45_4
  · exact hv.symm ▸ k45_5
  · exact hv.symm ▸ k45_6
  · exact hv.symm ▸ k45_7
  · exact hv.symm ▸ k45_8
#print axioms close45
end AK3.Cost13.Batch
