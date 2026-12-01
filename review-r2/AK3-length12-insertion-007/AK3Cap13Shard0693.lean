import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix693 : List Int := [-1,-1,6,1,-6,-6]
private def w693_0 : List Int := [1,6,1,6,-1,-1,-1,-1,6,1,-6,-6]
private theorem k693_0 : ClosedSkeleton12 w693_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w693_1 : List Int := [6,1,6,6,-1,-1,-1,-1,6,1,-6,-6]
private theorem k693_1 : ClosedSkeleton12 w693_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w693_2 : List Int := [6,6,-1,-1,-6,-1,-1,-1,6,1,-6,-6]
private theorem k693_2 : ClosedSkeleton12 w693_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w693_3 : List Int := [-1,6,6,-1,-6,-1,-1,-1,6,1,-6,-6]
private theorem k693_3 : ClosedSkeleton12 w693_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w693_4 : List Int := [-6,-1,-1,6,6,-1,-1,-1,6,1,-6,-6]
private theorem k693_4 : ClosedSkeleton12 w693_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w693_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w693_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w693_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w693_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w693_4 28 (by decide +kernel))
private def w693_5 : List Int := [6,6,-1,-6,-1,-6,-1,-1,6,1,-6,-6]
private theorem k693_5 : ClosedSkeleton12 w693_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w693_6 : List Int := [-6,-1,-6,1,1,-6,-1,-1,6,1,-6,-6]
private theorem k693_6 : ClosedSkeleton12 w693_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w693_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w693_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w693_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w693_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w693_6 28 (by decide +kernel))
private def w693_7 : List Int := [-1,-1,6,-1,-6,-6,-1,-1,6,1,-6,-6]
private theorem k693_7 : ClosedSkeleton12 w693_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w693_8 : List Int := [6,1,6,-1,-1,6,-1,-1,6,1,-6,-6]
private theorem k693_8 : ClosedSkeleton12 w693_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w693_9 : List Int := [-6,-6,1,6,1,6,-1,-1,6,1,-6,-6]
private theorem k693_9 : ClosedSkeleton12 w693_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w693_10 : List Int := [1,1,6,-1,6,6,-1,-1,6,1,-6,-6]
private theorem k693_10 : ClosedSkeleton12 w693_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket693 : List (List Int) := [w693_0,w693_1,w693_2,w693_3,w693_4,w693_5,w693_6,w693_7,w693_8,w693_9,w693_10]
private theorem cov693 : dfaShardWords suffix693 6 = bucket693 := by decide +kernel
theorem close693 (v : List Int) (hv : v ∈ dfaShardWords suffix693 6) : ClosedSkeleton12 v := by
  rw [cov693] at hv
  simp only [bucket693,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k693_0
  · exact hv.symm ▸ k693_1
  · exact hv.symm ▸ k693_2
  · exact hv.symm ▸ k693_3
  · exact hv.symm ▸ k693_4
  · exact hv.symm ▸ k693_5
  · exact hv.symm ▸ k693_6
  · exact hv.symm ▸ k693_7
  · exact hv.symm ▸ k693_8
  · exact hv.symm ▸ k693_9
  · exact hv.symm ▸ k693_10
#print axioms close693
end AK3.Cost13.Batch
