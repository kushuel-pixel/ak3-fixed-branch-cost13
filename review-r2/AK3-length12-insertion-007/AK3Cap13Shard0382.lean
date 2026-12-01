import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix382 : List Int := [1,-6,-1,-6,-6,1]
private def w382_0 : List Int := [1,1,1,1,1,1,1,-6,-1,-6,-6,1]
private theorem k382_0 : ClosedSkeleton12 w382_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w382_1 : List Int := [6,6,-1,-6,-6,1,1,-6,-1,-6,-6,1]
private theorem k382_1 : ClosedSkeleton12 w382_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w382_2 : List Int := [1,6,1,-6,-1,-6,1,-6,-1,-6,-6,1]
private theorem k382_2 : ClosedSkeleton12 w382_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w382_3 : List Int := [6,-1,-6,-6,1,-6,1,-6,-1,-6,-6,1]
private theorem k382_3 : ClosedSkeleton12 w382_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w382_4 : List Int := [6,-1,6,6,1,-6,1,-6,-1,-6,-6,1]
private theorem k382_4 : ClosedSkeleton12 w382_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w382_5 : List Int := [-1,6,6,1,-6,-6,1,-6,-1,-6,-6,1]
private theorem k382_5 : ClosedSkeleton12 w382_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w382_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w382_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w382_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w382_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w382_5 28 (by decide +kernel))
private def w382_6 : List Int := [-6,-6,-6,-6,-6,-6,1,-6,-1,-6,-6,1]
private theorem k382_6 : ClosedSkeleton12 w382_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w382_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w382_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w382_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w382_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w382_6 28 (by decide +kernel))
private def w382_7 : List Int := [1,1,-6,-1,-1,6,1,-6,-1,-6,-6,1]
private theorem k382_7 : ClosedSkeleton12 w382_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w382_8 : List Int := [6,6,6,6,6,6,1,-6,-1,-6,-6,1]
private theorem k382_8 : ClosedSkeleton12 w382_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w382_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w382_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w382_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w382_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w382_8 28 (by decide +kernel))
def bucket382 : List (List Int) := [w382_0,w382_1,w382_2,w382_3,w382_4,w382_5,w382_6,w382_7,w382_8]
private theorem cov382 : dfaShardWords suffix382 6 = bucket382 := by decide +kernel
theorem close382 (v : List Int) (hv : v ∈ dfaShardWords suffix382 6) : ClosedSkeleton12 v := by
  rw [cov382] at hv
  simp only [bucket382,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k382_0
  · exact hv.symm ▸ k382_1
  · exact hv.symm ▸ k382_2
  · exact hv.symm ▸ k382_3
  · exact hv.symm ▸ k382_4
  · exact hv.symm ▸ k382_5
  · exact hv.symm ▸ k382_6
  · exact hv.symm ▸ k382_7
  · exact hv.symm ▸ k382_8
#print axioms close382
end AK3.Cost13.Batch
