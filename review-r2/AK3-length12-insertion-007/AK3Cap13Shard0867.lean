import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix867 : List Int := [-1,-6,-1,6,1,6]
private def w867_0 : List Int := [6,-1,-6,-1,-1,-1,-1,-6,-1,6,1,6]
private theorem k867_0 : ClosedSkeleton12 w867_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w867_1 : List Int := [6,-1,6,-1,-1,-1,-1,-6,-1,6,1,6]
private theorem k867_1 : ClosedSkeleton12 w867_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w867_2 : List Int := [-6,-1,-1,-1,-6,-1,-1,-6,-1,6,1,6]
private theorem k867_2 : ClosedSkeleton12 w867_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w867_3 : List Int := [-6,1,1,1,-6,-1,-1,-6,-1,6,1,6]
private theorem k867_3 : ClosedSkeleton12 w867_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w867_4 : List Int := [1,1,-6,1,-6,-1,-1,-6,-1,6,1,6]
private theorem k867_4 : ClosedSkeleton12 w867_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w867_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w867_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w867_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w867_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w867_4 28 (by decide +kernel))
private def w867_5 : List Int := [-1,-6,1,6,6,-1,-1,-6,-1,6,1,6]
private theorem k867_5 : ClosedSkeleton12 w867_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w867_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w867_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w867_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w867_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w867_5 28 (by decide +kernel))
private def w867_6 : List Int := [6,6,6,6,-1,-6,-1,-6,-1,6,1,6]
private theorem k867_6 : ClosedSkeleton12 w867_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w867_7 : List Int := [-6,-6,-1,-6,-6,-6,-1,-6,-1,6,1,6]
private theorem k867_7 : ClosedSkeleton12 w867_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w867_8 : List Int := [6,6,6,6,-1,6,-1,-6,-1,6,1,6]
private theorem k867_8 : ClosedSkeleton12 w867_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w867_9 : List Int := [-6,-6,-1,6,6,6,-1,-6,-1,6,1,6]
private theorem k867_9 : ClosedSkeleton12 w867_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket867 : List (List Int) := [w867_0,w867_1,w867_2,w867_3,w867_4,w867_5,w867_6,w867_7,w867_8,w867_9]
private theorem cov867 : dfaShardWords suffix867 6 = bucket867 := by decide +kernel
theorem close867 (v : List Int) (hv : v ∈ dfaShardWords suffix867 6) : ClosedSkeleton12 v := by
  rw [cov867] at hv
  simp only [bucket867,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k867_0
  · exact hv.symm ▸ k867_1
  · exact hv.symm ▸ k867_2
  · exact hv.symm ▸ k867_3
  · exact hv.symm ▸ k867_4
  · exact hv.symm ▸ k867_5
  · exact hv.symm ▸ k867_6
  · exact hv.symm ▸ k867_7
  · exact hv.symm ▸ k867_8
  · exact hv.symm ▸ k867_9
#print axioms close867
end AK3.Cost13.Batch
