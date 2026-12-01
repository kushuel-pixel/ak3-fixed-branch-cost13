import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix783 : List Int := [-1,-1,-1,6,-1,6]
private def w783_0 : List Int := [6,-1,-6,-6,-1,-1,-1,-1,-1,6,-1,6]
private theorem k783_0 : ClosedSkeleton12 w783_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w783_1 : List Int := [6,-1,6,6,-1,-1,-1,-1,-1,6,-1,6]
private theorem k783_1 : ClosedSkeleton12 w783_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w783_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w783_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w783_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w783_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w783_1 28 (by decide +kernel))
private def w783_2 : List Int := [1,-6,-6,1,-6,-1,-1,-1,-1,6,-1,6]
private theorem k783_2 : ClosedSkeleton12 w783_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w783_3 : List Int := [-6,-1,6,-1,-1,6,-1,-1,-1,6,-1,6]
private theorem k783_3 : ClosedSkeleton12 w783_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w783_4 : List Int := [1,-6,-6,-6,-1,6,-1,-1,-1,6,-1,6]
private theorem k783_4 : ClosedSkeleton12 w783_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w783_5 : List Int := [1,6,6,6,-1,6,-1,-1,-1,6,-1,6]
private theorem k783_5 : ClosedSkeleton12 w783_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w783_6 : List Int := [-1,-6,-6,-6,1,6,-1,-1,-1,6,-1,6]
private theorem k783_6 : ClosedSkeleton12 w783_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w783_7 : List Int := [6,6,-1,6,1,6,-1,-1,-1,6,-1,6]
private theorem k783_7 : ClosedSkeleton12 w783_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w783_8 : List Int := [-1,6,6,6,1,6,-1,-1,-1,6,-1,6]
private theorem k783_8 : ClosedSkeleton12 w783_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w783_9 : List Int := [-6,-1,-1,-1,6,6,-1,-1,-1,6,-1,6]
private theorem k783_9 : ClosedSkeleton12 w783_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w783_10 : List Int := [-6,1,1,1,6,6,-1,-1,-1,6,-1,6]
private theorem k783_10 : ClosedSkeleton12 w783_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w783_11 : List Int := [1,1,-6,1,6,6,-1,-1,-1,6,-1,6]
private theorem k783_11 : ClosedSkeleton12 w783_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w783_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w783_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w783_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w783_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w783_11 28 (by decide +kernel))
def bucket783 : List (List Int) := [w783_0,w783_1,w783_2,w783_3,w783_4,w783_5,w783_6,w783_7,w783_8,w783_9,w783_10,w783_11]
private theorem cov783 : dfaShardWords suffix783 6 = bucket783 := by decide +kernel
theorem close783 (v : List Int) (hv : v ∈ dfaShardWords suffix783 6) : ClosedSkeleton12 v := by
  rw [cov783] at hv
  simp only [bucket783,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k783_0
  · exact hv.symm ▸ k783_1
  · exact hv.symm ▸ k783_2
  · exact hv.symm ▸ k783_3
  · exact hv.symm ▸ k783_4
  · exact hv.symm ▸ k783_5
  · exact hv.symm ▸ k783_6
  · exact hv.symm ▸ k783_7
  · exact hv.symm ▸ k783_8
  · exact hv.symm ▸ k783_9
  · exact hv.symm ▸ k783_10
  · exact hv.symm ▸ k783_11
#print axioms close783
end AK3.Cost13.Batch
