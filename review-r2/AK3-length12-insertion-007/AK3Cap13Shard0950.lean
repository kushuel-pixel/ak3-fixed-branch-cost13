import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix950 : List Int := [-6,-6,-1,6,6,6]
private def w950_0 : List Int := [1,1,6,6,-1,-1,-6,-6,-1,6,6,6]
private theorem k950_0 : ClosedSkeleton12 w950_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w950_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w950_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w950_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w950_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w950_0 28 (by decide +kernel))
private def w950_1 : List Int := [-6,1,6,-1,-6,-1,-6,-6,-1,6,6,6]
private theorem k950_1 : ClosedSkeleton12 w950_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w950_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w950_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w950_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w950_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w950_1 28 (by decide +kernel))
private def w950_2 : List Int := [-6,1,6,1,-6,-1,-6,-6,-1,6,6,6]
private theorem k950_2 : ClosedSkeleton12 w950_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w950_3 : List Int := [6,1,-6,-1,6,-1,-6,-6,-1,6,6,6]
private theorem k950_3 : ClosedSkeleton12 w950_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w950_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w950_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w950_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w950_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w950_3 28 (by decide +kernel))
private def w950_4 : List Int := [-1,-6,-6,-6,-6,1,-6,-6,-1,6,6,6]
private theorem k950_4 : ClosedSkeleton12 w950_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w950_5 : List Int := [1,-6,-1,6,-1,-6,-6,-6,-1,6,6,6]
private theorem k950_5 : ClosedSkeleton12 w950_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w950_6 : List Int := [1,-6,1,6,-1,-6,-6,-6,-1,6,6,6]
private theorem k950_6 : ClosedSkeleton12 w950_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w950_7 : List Int := [-6,-1,-6,-6,1,-6,-6,-6,-1,6,6,6]
private theorem k950_7 : ClosedSkeleton12 w950_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket950 : List (List Int) := [w950_0,w950_1,w950_2,w950_3,w950_4,w950_5,w950_6,w950_7]
private theorem cov950 : dfaShardWords suffix950 6 = bucket950 := by decide +kernel
theorem close950 (v : List Int) (hv : v ∈ dfaShardWords suffix950 6) : ClosedSkeleton12 v := by
  rw [cov950] at hv
  simp only [bucket950,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k950_0
  · exact hv.symm ▸ k950_1
  · exact hv.symm ▸ k950_2
  · exact hv.symm ▸ k950_3
  · exact hv.symm ▸ k950_4
  · exact hv.symm ▸ k950_5
  · exact hv.symm ▸ k950_6
  · exact hv.symm ▸ k950_7
#print axioms close950
end AK3.Cost13.Batch
