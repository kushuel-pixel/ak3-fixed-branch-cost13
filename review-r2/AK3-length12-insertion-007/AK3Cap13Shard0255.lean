import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix255 : List Int := [1,1,-6,1,1,1]
private def w255_0 : List Int := [1,6,-1,-6,1,1,1,1,-6,1,1,1]
private theorem k255_0 : ClosedSkeleton12 w255_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w255_1 : List Int := [6,6,1,1,-6,1,1,1,-6,1,1,1]
private theorem k255_1 : ClosedSkeleton12 w255_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w255_2 : List Int := [-1,-1,-1,-1,6,1,1,1,-6,1,1,1]
private theorem k255_2 : ClosedSkeleton12 w255_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w255_3 : List Int := [-6,1,1,6,6,1,1,1,-6,1,1,1]
private theorem k255_3 : ClosedSkeleton12 w255_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w255_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w255_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w255_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w255_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w255_3 28 (by decide +kernel))
private def w255_4 : List Int := [-6,-1,-6,-1,-1,-6,1,1,-6,1,1,1]
private theorem k255_4 : ClosedSkeleton12 w255_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w255_5 : List Int := [6,6,-1,-6,1,-6,1,1,-6,1,1,1]
private theorem k255_5 : ClosedSkeleton12 w255_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w255_6 : List Int := [1,1,6,1,-6,-6,1,1,-6,1,1,1]
private theorem k255_6 : ClosedSkeleton12 w255_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w255_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w255_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w255_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w255_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w255_6 28 (by decide +kernel))
private def w255_7 : List Int := [-1,6,1,-6,-6,-6,1,1,-6,1,1,1]
private theorem k255_7 : ClosedSkeleton12 w255_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w255_8 : List Int := [-6,-1,-6,-1,-1,6,1,1,-6,1,1,1]
private theorem k255_8 : ClosedSkeleton12 w255_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w255_9 : List Int := [6,6,-1,-6,1,6,1,1,-6,1,1,1]
private theorem k255_9 : ClosedSkeleton12 w255_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w255_10 : List Int := [1,1,6,1,6,6,1,1,-6,1,1,1]
private theorem k255_10 : ClosedSkeleton12 w255_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w255_11 : List Int := [-1,6,1,6,6,6,1,1,-6,1,1,1]
private theorem k255_11 : ClosedSkeleton12 w255_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket255 : List (List Int) := [w255_0,w255_1,w255_2,w255_3,w255_4,w255_5,w255_6,w255_7,w255_8,w255_9,w255_10,w255_11]
private theorem cov255 : dfaShardWords suffix255 6 = bucket255 := by decide +kernel
theorem close255 (v : List Int) (hv : v ∈ dfaShardWords suffix255 6) : ClosedSkeleton12 v := by
  rw [cov255] at hv
  simp only [bucket255,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k255_0
  · exact hv.symm ▸ k255_1
  · exact hv.symm ▸ k255_2
  · exact hv.symm ▸ k255_3
  · exact hv.symm ▸ k255_4
  · exact hv.symm ▸ k255_5
  · exact hv.symm ▸ k255_6
  · exact hv.symm ▸ k255_7
  · exact hv.symm ▸ k255_8
  · exact hv.symm ▸ k255_9
  · exact hv.symm ▸ k255_10
  · exact hv.symm ▸ k255_11
#print axioms close255
end AK3.Cost13.Batch
