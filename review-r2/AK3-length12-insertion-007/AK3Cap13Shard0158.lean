import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix158 : List Int := [6,1,-6,-6,-6,-1]
private def w158_0 : List Int := [6,6,-1,-1,-1,-1,6,1,-6,-6,-6,-1]
private theorem k158_0 : ClosedSkeleton12 w158_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w158_1 : List Int := [-1,6,6,-1,-1,-1,6,1,-6,-6,-6,-1]
private theorem k158_1 : ClosedSkeleton12 w158_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w158_2 : List Int := [-6,-1,6,1,-6,-1,6,1,-6,-6,-6,-1]
private theorem k158_2 : ClosedSkeleton12 w158_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w158_3 : List Int := [6,-1,-6,1,6,-1,6,1,-6,-6,-6,-1]
private theorem k158_3 : ClosedSkeleton12 w158_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w158_4 : List Int := [6,-1,6,1,6,-1,6,1,-6,-6,-6,-1]
private theorem k158_4 : ClosedSkeleton12 w158_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w158_5 : List Int := [-1,-1,-1,6,6,-1,6,1,-6,-6,-6,-1]
private theorem k158_5 : ClosedSkeleton12 w158_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w158_6 : List Int := [1,1,1,6,6,-1,6,1,-6,-6,-6,-1]
private theorem k158_6 : ClosedSkeleton12 w158_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w158_7 : List Int := [-1,6,6,1,1,1,6,1,-6,-6,-6,-1]
private theorem k158_7 : ClosedSkeleton12 w158_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w158_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w158_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w158_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w158_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w158_7 28 (by decide +kernel))
private def w158_8 : List Int := [-6,-6,-6,-6,1,1,6,1,-6,-6,-6,-1]
private theorem k158_8 : ClosedSkeleton12 w158_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w158_9 : List Int := [-6,1,6,-1,-6,1,6,1,-6,-6,-6,-1]
private theorem k158_9 : ClosedSkeleton12 w158_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w158_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w158_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w158_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w158_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w158_9 28 (by decide +kernel))
private def w158_10 : List Int := [-6,1,6,1,-6,1,6,1,-6,-6,-6,-1]
private theorem k158_10 : ClosedSkeleton12 w158_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w158_11 : List Int := [6,1,-6,-1,6,1,6,1,-6,-6,-6,-1]
private theorem k158_11 : ClosedSkeleton12 w158_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w158_12 : List Int := [-1,6,1,-6,-1,6,6,1,-6,-6,-6,-1]
private theorem k158_12 : ClosedSkeleton12 w158_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w158_13 : List Int := [-1,6,1,6,-1,6,6,1,-6,-6,-6,-1]
private theorem k158_13 : ClosedSkeleton12 w158_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w158_14 : List Int := [1,6,-1,-6,1,6,6,1,-6,-6,-6,-1]
private theorem k158_14 : ClosedSkeleton12 w158_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w158_15 : List Int := [-1,-1,-1,-1,6,6,6,1,-6,-6,-6,-1]
private theorem k158_15 : ClosedSkeleton12 w158_15 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w158_16 : List Int := [-6,1,1,6,6,6,6,1,-6,-6,-6,-1]
private theorem k158_16 : ClosedSkeleton12 w158_16 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket158 : List (List Int) := [w158_0,w158_1,w158_2,w158_3,w158_4,w158_5,w158_6,w158_7,w158_8,w158_9,w158_10,w158_11,w158_12,w158_13,w158_14,w158_15,w158_16]
private theorem cov158 : dfaShardWords suffix158 6 = bucket158 := by decide +kernel
theorem close158 (v : List Int) (hv : v ∈ dfaShardWords suffix158 6) : ClosedSkeleton12 v := by
  rw [cov158] at hv
  simp only [bucket158,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k158_0
  · exact hv.symm ▸ k158_1
  · exact hv.symm ▸ k158_2
  · exact hv.symm ▸ k158_3
  · exact hv.symm ▸ k158_4
  · exact hv.symm ▸ k158_5
  · exact hv.symm ▸ k158_6
  · exact hv.symm ▸ k158_7
  · exact hv.symm ▸ k158_8
  · exact hv.symm ▸ k158_9
  · exact hv.symm ▸ k158_10
  · exact hv.symm ▸ k158_11
  · exact hv.symm ▸ k158_12
  · exact hv.symm ▸ k158_13
  · exact hv.symm ▸ k158_14
  · exact hv.symm ▸ k158_15
  · exact hv.symm ▸ k158_16
#print axioms close158
end AK3.Cost13.Batch
