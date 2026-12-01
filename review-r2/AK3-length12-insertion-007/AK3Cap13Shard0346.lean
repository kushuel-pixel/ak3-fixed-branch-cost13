import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix346 : List Int := [-6,1,6,-1,-6,1]
private def w346_0 : List Int := [-6,1,-6,-6,-6,-1,-6,1,6,-1,-6,1]
private theorem k346_0 : ClosedSkeleton12 w346_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w346_1 : List Int := [-6,1,6,6,6,-1,-6,1,6,-1,-6,1]
private theorem k346_1 : ClosedSkeleton12 w346_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w346_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w346_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w346_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w346_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w346_1 28 (by decide +kernel))
private def w346_2 : List Int := [-1,-6,1,1,1,1,-6,1,6,-1,-6,1]
private theorem k346_2 : ClosedSkeleton12 w346_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w346_3 : List Int := [-6,-6,-6,-1,-6,1,-6,1,6,-1,-6,1]
private theorem k346_3 : ClosedSkeleton12 w346_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w346_4 : List Int := [6,6,6,-1,-6,1,-6,1,6,-1,-6,1]
private theorem k346_4 : ClosedSkeleton12 w346_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w346_5 : List Int := [-6,-1,-6,-6,-6,1,-6,1,6,-1,-6,1]
private theorem k346_5 : ClosedSkeleton12 w346_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w346_6 : List Int := [-6,-1,6,6,6,1,-6,1,6,-1,-6,1]
private theorem k346_6 : ClosedSkeleton12 w346_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w346_7 : List Int := [-6,1,1,6,1,-6,-6,1,6,-1,-6,1]
private theorem k346_7 : ClosedSkeleton12 w346_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w346_8 : List Int := [6,-1,-6,1,-6,-6,-6,1,6,-1,-6,1]
private theorem k346_8 : ClosedSkeleton12 w346_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w346_9 : List Int := [6,-1,6,1,-6,-6,-6,1,6,-1,-6,1]
private theorem k346_9 : ClosedSkeleton12 w346_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w346_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w346_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w346_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w346_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w346_9 28 (by decide +kernel))
def bucket346 : List (List Int) := [w346_0,w346_1,w346_2,w346_3,w346_4,w346_5,w346_6,w346_7,w346_8,w346_9]
private theorem cov346 : dfaShardWords suffix346 6 = bucket346 := by decide +kernel
theorem close346 (v : List Int) (hv : v ∈ dfaShardWords suffix346 6) : ClosedSkeleton12 v := by
  rw [cov346] at hv
  simp only [bucket346,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k346_0
  · exact hv.symm ▸ k346_1
  · exact hv.symm ▸ k346_2
  · exact hv.symm ▸ k346_3
  · exact hv.symm ▸ k346_4
  · exact hv.symm ▸ k346_5
  · exact hv.symm ▸ k346_6
  · exact hv.symm ▸ k346_7
  · exact hv.symm ▸ k346_8
  · exact hv.symm ▸ k346_9
#print axioms close346
end AK3.Cost13.Batch
