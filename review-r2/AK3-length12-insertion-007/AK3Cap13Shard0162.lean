import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix162 : List Int := [-1,-1,-1,-1,6,-1]
private def w162_0 : List Int := [-6,-1,-1,-1,-1,-1,-1,-1,-1,-1,6,-1]
private theorem k162_0 : ClosedSkeleton12 w162_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w162_1 : List Int := [-1,-1,-1,-1,-6,-1,-1,-1,-1,-1,6,-1]
private theorem k162_1 : ClosedSkeleton12 w162_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w162_2 : List Int := [-6,1,6,-1,-1,-6,-1,-1,-1,-1,6,-1]
private theorem k162_2 : ClosedSkeleton12 w162_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w162_3 : List Int := [6,6,1,6,-1,-6,-1,-1,-1,-1,6,-1]
private theorem k162_3 : ClosedSkeleton12 w162_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w162_4 : List Int := [-6,1,6,1,1,-6,-1,-1,-1,-1,6,-1]
private theorem k162_4 : ClosedSkeleton12 w162_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w162_5 : List Int := [6,6,1,6,1,-6,-1,-1,-1,-1,6,-1]
private theorem k162_5 : ClosedSkeleton12 w162_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w162_6 : List Int := [-1,-6,-1,-6,-6,-6,-1,-1,-1,-1,6,-1]
private theorem k162_6 : ClosedSkeleton12 w162_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w162_7 : List Int := [-6,-6,1,-6,-1,6,-1,-1,-1,-1,6,-1]
private theorem k162_7 : ClosedSkeleton12 w162_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w162_8 : List Int := [6,1,-6,1,1,6,-1,-1,-1,-1,6,-1]
private theorem k162_8 : ClosedSkeleton12 w162_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w162_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w162_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w162_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w162_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w162_8 28 (by decide +kernel))
private def w162_9 : List Int := [-1,-6,-1,6,6,6,-1,-1,-1,-1,6,-1]
private theorem k162_9 : ClosedSkeleton12 w162_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket162 : List (List Int) := [w162_0,w162_1,w162_2,w162_3,w162_4,w162_5,w162_6,w162_7,w162_8,w162_9]
private theorem cov162 : dfaShardWords suffix162 6 = bucket162 := by decide +kernel
theorem close162 (v : List Int) (hv : v ∈ dfaShardWords suffix162 6) : ClosedSkeleton12 v := by
  rw [cov162] at hv
  simp only [bucket162,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k162_0
  · exact hv.symm ▸ k162_1
  · exact hv.symm ▸ k162_2
  · exact hv.symm ▸ k162_3
  · exact hv.symm ▸ k162_4
  · exact hv.symm ▸ k162_5
  · exact hv.symm ▸ k162_6
  · exact hv.symm ▸ k162_7
  · exact hv.symm ▸ k162_8
  · exact hv.symm ▸ k162_9
#print axioms close162
end AK3.Cost13.Batch
