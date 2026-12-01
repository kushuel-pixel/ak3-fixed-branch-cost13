import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix261 : List Int := [-1,-1,6,1,1,1]
private def w261_0 : List Int := [-6,-1,-1,-1,-1,-1,-1,-1,6,1,1,1]
private theorem k261_0 : ClosedSkeleton12 w261_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w261_1 : List Int := [-1,-1,-1,-1,-6,-1,-1,-1,6,1,1,1]
private theorem k261_1 : ClosedSkeleton12 w261_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w261_2 : List Int := [-6,1,6,-1,-1,-6,-1,-1,6,1,1,1]
private theorem k261_2 : ClosedSkeleton12 w261_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w261_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w261_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w261_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w261_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w261_2 28 (by decide +kernel))
private def w261_3 : List Int := [6,6,1,6,-1,-6,-1,-1,6,1,1,1]
private theorem k261_3 : ClosedSkeleton12 w261_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w261_4 : List Int := [-6,1,6,1,1,-6,-1,-1,6,1,1,1]
private theorem k261_4 : ClosedSkeleton12 w261_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w261_5 : List Int := [6,6,1,6,1,-6,-1,-1,6,1,1,1]
private theorem k261_5 : ClosedSkeleton12 w261_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w261_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w261_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w261_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w261_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w261_5 28 (by decide +kernel))
private def w261_6 : List Int := [-1,-6,-1,-6,-6,-6,-1,-1,6,1,1,1]
private theorem k261_6 : ClosedSkeleton12 w261_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w261_7 : List Int := [-6,-6,1,-6,-1,6,-1,-1,6,1,1,1]
private theorem k261_7 : ClosedSkeleton12 w261_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w261_8 : List Int := [6,1,-6,1,1,6,-1,-1,6,1,1,1]
private theorem k261_8 : ClosedSkeleton12 w261_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w261_9 : List Int := [-1,-6,-1,6,6,6,-1,-1,6,1,1,1]
private theorem k261_9 : ClosedSkeleton12 w261_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket261 : List (List Int) := [w261_0,w261_1,w261_2,w261_3,w261_4,w261_5,w261_6,w261_7,w261_8,w261_9]
private theorem cov261 : dfaShardWords suffix261 6 = bucket261 := by decide +kernel
theorem close261 (v : List Int) (hv : v ∈ dfaShardWords suffix261 6) : ClosedSkeleton12 v := by
  rw [cov261] at hv
  simp only [bucket261,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k261_0
  · exact hv.symm ▸ k261_1
  · exact hv.symm ▸ k261_2
  · exact hv.symm ▸ k261_3
  · exact hv.symm ▸ k261_4
  · exact hv.symm ▸ k261_5
  · exact hv.symm ▸ k261_6
  · exact hv.symm ▸ k261_7
  · exact hv.symm ▸ k261_8
  · exact hv.symm ▸ k261_9
#print axioms close261
end AK3.Cost13.Batch
