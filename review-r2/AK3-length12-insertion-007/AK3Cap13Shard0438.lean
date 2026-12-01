import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix438 : List Int := [-1,6,1,1,6,1]
private def w438_0 : List Int := [6,1,6,-1,-1,-1,-1,6,1,1,6,1]
private theorem k438_0 : ClosedSkeleton12 w438_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w438_1 : List Int := [-1,6,-1,-6,-6,-1,-1,6,1,1,6,1]
private theorem k438_1 : ClosedSkeleton12 w438_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w438_2 : List Int := [1,1,6,-1,6,-1,-1,6,1,1,6,1]
private theorem k438_2 : ClosedSkeleton12 w438_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w438_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w438_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w438_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w438_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w438_2 28 (by decide +kernel))
private def w438_3 : List Int := [-6,-1,-1,-6,1,-6,-1,6,1,1,6,1]
private theorem k438_3 : ClosedSkeleton12 w438_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w438_4 : List Int := [6,-1,-6,-1,-6,-6,-1,6,1,1,6,1]
private theorem k438_4 : ClosedSkeleton12 w438_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w438_5 : List Int := [6,-1,6,-1,-6,-6,-1,6,1,1,6,1]
private theorem k438_5 : ClosedSkeleton12 w438_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w438_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w438_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w438_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w438_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w438_5 28 (by decide +kernel))
private def w438_6 : List Int := [6,1,1,-6,-1,6,-1,6,1,1,6,1]
private theorem k438_6 : ClosedSkeleton12 w438_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w438_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w438_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w438_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w438_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w438_6 28 (by decide +kernel))
private def w438_7 : List Int := [6,1,1,6,-1,6,-1,6,1,1,6,1]
private theorem k438_7 : ClosedSkeleton12 w438_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w438_8 : List Int := [6,6,6,6,1,6,-1,6,1,1,6,1]
private theorem k438_8 : ClosedSkeleton12 w438_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w438_9 : List Int := [-6,1,-6,1,6,6,-1,6,1,1,6,1]
private theorem k438_9 : ClosedSkeleton12 w438_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket438 : List (List Int) := [w438_0,w438_1,w438_2,w438_3,w438_4,w438_5,w438_6,w438_7,w438_8,w438_9]
private theorem cov438 : dfaShardWords suffix438 6 = bucket438 := by decide +kernel
theorem close438 (v : List Int) (hv : v ∈ dfaShardWords suffix438 6) : ClosedSkeleton12 v := by
  rw [cov438] at hv
  simp only [bucket438,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k438_0
  · exact hv.symm ▸ k438_1
  · exact hv.symm ▸ k438_2
  · exact hv.symm ▸ k438_3
  · exact hv.symm ▸ k438_4
  · exact hv.symm ▸ k438_5
  · exact hv.symm ▸ k438_6
  · exact hv.symm ▸ k438_7
  · exact hv.symm ▸ k438_8
  · exact hv.symm ▸ k438_9
#print axioms close438
end AK3.Cost13.Batch
