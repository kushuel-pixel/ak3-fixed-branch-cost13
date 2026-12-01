import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix565 : List Int := [1,6,6,6,-1,-6]
private def w565_0 : List Int := [1,1,6,1,1,1,1,6,6,6,-1,-6]
private theorem k565_0 : ClosedSkeleton12 w565_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w565_1 : List Int := [-1,6,1,-6,1,1,1,6,6,6,-1,-6]
private theorem k565_1 : ClosedSkeleton12 w565_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w565_2 : List Int := [-1,6,1,6,1,1,1,6,6,6,-1,-6]
private theorem k565_2 : ClosedSkeleton12 w565_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w565_3 : List Int := [1,-6,-6,-1,-6,1,1,6,6,6,-1,-6]
private theorem k565_3 : ClosedSkeleton12 w565_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w565_4 : List Int := [-1,-6,-1,-1,-1,-6,1,6,6,6,-1,-6]
private theorem k565_4 : ClosedSkeleton12 w565_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w565_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w565_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w565_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w565_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w565_4 28 (by decide +kernel))
private def w565_5 : List Int := [-1,-1,-1,-6,-1,-6,1,6,6,6,-1,-6]
private theorem k565_5 : ClosedSkeleton12 w565_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w565_6 : List Int := [1,1,1,-6,-1,-6,1,6,6,6,-1,-6]
private theorem k565_6 : ClosedSkeleton12 w565_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w565_7 : List Int := [-1,-6,1,1,1,-6,1,6,6,6,-1,-6]
private theorem k565_7 : ClosedSkeleton12 w565_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w565_8 : List Int := [-6,-6,-6,-1,-6,-6,1,6,6,6,-1,-6]
private theorem k565_8 : ClosedSkeleton12 w565_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w565_9 : List Int := [6,6,6,-1,-6,-6,1,6,6,6,-1,-6]
private theorem k565_9 : ClosedSkeleton12 w565_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w565_10 : List Int := [-6,-1,-6,-6,-6,-6,1,6,6,6,-1,-6]
private theorem k565_10 : ClosedSkeleton12 w565_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w565_11 : List Int := [1,-6,-6,-6,1,6,1,6,6,6,-1,-6]
private theorem k565_11 : ClosedSkeleton12 w565_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w565_12 : List Int := [1,6,6,6,1,6,1,6,6,6,-1,-6]
private theorem k565_12 : ClosedSkeleton12 w565_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket565 : List (List Int) := [w565_0,w565_1,w565_2,w565_3,w565_4,w565_5,w565_6,w565_7,w565_8,w565_9,w565_10,w565_11,w565_12]
private theorem cov565 : dfaShardWords suffix565 6 = bucket565 := by decide +kernel
theorem close565 (v : List Int) (hv : v ∈ dfaShardWords suffix565 6) : ClosedSkeleton12 v := by
  rw [cov565] at hv
  simp only [bucket565,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k565_0
  · exact hv.symm ▸ k565_1
  · exact hv.symm ▸ k565_2
  · exact hv.symm ▸ k565_3
  · exact hv.symm ▸ k565_4
  · exact hv.symm ▸ k565_5
  · exact hv.symm ▸ k565_6
  · exact hv.symm ▸ k565_7
  · exact hv.symm ▸ k565_8
  · exact hv.symm ▸ k565_9
  · exact hv.symm ▸ k565_10
  · exact hv.symm ▸ k565_11
  · exact hv.symm ▸ k565_12
#print axioms close565
end AK3.Cost13.Batch
