import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix614 : List Int := [6,-1,-6,-6,1,-6]
private def w614_0 : List Int := [-6,1,6,-1,-1,-1,6,-1,-6,-6,1,-6]
private theorem k614_0 : ClosedSkeleton12 w614_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w614_1 : List Int := [6,6,1,6,-1,-1,6,-1,-6,-6,1,-6]
private theorem k614_1 : ClosedSkeleton12 w614_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w614_2 : List Int := [-1,-6,-1,-6,-6,-1,6,-1,-6,-6,1,-6]
private theorem k614_2 : ClosedSkeleton12 w614_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w614_3 : List Int := [1,1,-6,-1,6,-1,6,-1,-6,-6,1,-6]
private theorem k614_3 : ClosedSkeleton12 w614_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w614_4 : List Int := [-6,1,6,1,1,1,6,-1,-6,-6,1,-6]
private theorem k614_4 : ClosedSkeleton12 w614_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w614_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w614_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w614_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w614_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w614_4 28 (by decide +kernel))
private def w614_5 : List Int := [6,6,1,6,1,1,6,-1,-6,-6,1,-6]
private theorem k614_5 : ClosedSkeleton12 w614_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w614_6 : List Int := [-1,-6,-1,-6,-6,1,6,-1,-6,-6,1,-6]
private theorem k614_6 : ClosedSkeleton12 w614_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w614_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w614_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w614_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w614_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w614_6 28 (by decide +kernel))
private def w614_7 : List Int := [1,1,-6,-1,6,1,6,-1,-6,-6,1,-6]
private theorem k614_7 : ClosedSkeleton12 w614_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w614_8 : List Int := [1,1,6,6,-1,6,6,-1,-6,-6,1,-6]
private theorem k614_8 : ClosedSkeleton12 w614_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w614_9 : List Int := [-1,6,6,1,1,6,6,-1,-6,-6,1,-6]
private theorem k614_9 : ClosedSkeleton12 w614_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w614_10 : List Int := [-6,-6,-6,-6,1,6,6,-1,-6,-6,1,-6]
private theorem k614_10 : ClosedSkeleton12 w614_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w614_11 : List Int := [6,1,-6,-1,6,6,6,-1,-6,-6,1,-6]
private theorem k614_11 : ClosedSkeleton12 w614_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket614 : List (List Int) := [w614_0,w614_1,w614_2,w614_3,w614_4,w614_5,w614_6,w614_7,w614_8,w614_9,w614_10,w614_11]
private theorem cov614 : dfaShardWords suffix614 6 = bucket614 := by decide +kernel
theorem close614 (v : List Int) (hv : v ∈ dfaShardWords suffix614 6) : ClosedSkeleton12 v := by
  rw [cov614] at hv
  simp only [bucket614,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k614_0
  · exact hv.symm ▸ k614_1
  · exact hv.symm ▸ k614_2
  · exact hv.symm ▸ k614_3
  · exact hv.symm ▸ k614_4
  · exact hv.symm ▸ k614_5
  · exact hv.symm ▸ k614_6
  · exact hv.symm ▸ k614_7
  · exact hv.symm ▸ k614_8
  · exact hv.symm ▸ k614_9
  · exact hv.symm ▸ k614_10
  · exact hv.symm ▸ k614_11
#print axioms close614
end AK3.Cost13.Batch
