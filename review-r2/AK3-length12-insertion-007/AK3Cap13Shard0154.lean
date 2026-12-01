import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix154 : List Int := [-6,-1,-6,-6,-6,-1]
private def w154_0 : List Int := [1,-6,-6,-1,-1,-1,-6,-1,-6,-6,-6,-1]
private theorem k154_0 : ClosedSkeleton12 w154_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w154_1 : List Int := [-6,1,-6,1,-6,-1,-6,-1,-6,-6,-6,-1]
private theorem k154_1 : ClosedSkeleton12 w154_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w154_2 : List Int := [-6,-6,1,-6,-6,-1,-6,-1,-6,-6,-6,-1]
private theorem k154_2 : ClosedSkeleton12 w154_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w154_3 : List Int := [6,-1,-6,-1,6,-1,-6,-1,-6,-6,-6,-1]
private theorem k154_3 : ClosedSkeleton12 w154_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w154_4 : List Int := [6,-1,6,-1,6,-1,-6,-1,-6,-6,-6,-1]
private theorem k154_4 : ClosedSkeleton12 w154_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w154_5 : List Int := [1,-6,-6,1,1,1,-6,-1,-6,-6,-6,-1]
private theorem k154_5 : ClosedSkeleton12 w154_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w154_6 : List Int := [6,-1,-1,6,1,1,-6,-1,-6,-6,-6,-1]
private theorem k154_6 : ClosedSkeleton12 w154_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w154_7 : List Int := [-6,1,-6,-1,-6,1,-6,-1,-6,-6,-6,-1]
private theorem k154_7 : ClosedSkeleton12 w154_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w154_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w154_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w154_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w154_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w154_7 28 (by decide +kernel))
private def w154_8 : List Int := [6,1,-6,1,-6,1,-6,-1,-6,-6,-6,-1]
private theorem k154_8 : ClosedSkeleton12 w154_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w154_9 : List Int := [-6,-1,-6,-1,6,1,-6,-1,-6,-6,-6,-1]
private theorem k154_9 : ClosedSkeleton12 w154_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w154_10 : List Int := [-1,6,1,1,6,1,-6,-1,-6,-6,-6,-1]
private theorem k154_10 : ClosedSkeleton12 w154_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w154_11 : List Int := [-1,-1,-6,-1,-1,-6,-6,-1,-6,-6,-6,-1]
private theorem k154_11 : ClosedSkeleton12 w154_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w154_12 : List Int := [-1,-1,-6,1,1,-6,-6,-1,-6,-6,-6,-1]
private theorem k154_12 : ClosedSkeleton12 w154_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w154_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w154_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w154_12 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w154_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w154_12 28 (by decide +kernel))
private def w154_13 : List Int := [1,1,1,1,-6,-6,-6,-1,-6,-6,-6,-1]
private theorem k154_13 : ClosedSkeleton12 w154_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket154 : List (List Int) := [w154_0,w154_1,w154_2,w154_3,w154_4,w154_5,w154_6,w154_7,w154_8,w154_9,w154_10,w154_11,w154_12,w154_13]
private theorem cov154 : dfaShardWords suffix154 6 = bucket154 := by decide +kernel
theorem close154 (v : List Int) (hv : v ∈ dfaShardWords suffix154 6) : ClosedSkeleton12 v := by
  rw [cov154] at hv
  simp only [bucket154,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k154_0
  · exact hv.symm ▸ k154_1
  · exact hv.symm ▸ k154_2
  · exact hv.symm ▸ k154_3
  · exact hv.symm ▸ k154_4
  · exact hv.symm ▸ k154_5
  · exact hv.symm ▸ k154_6
  · exact hv.symm ▸ k154_7
  · exact hv.symm ▸ k154_8
  · exact hv.symm ▸ k154_9
  · exact hv.symm ▸ k154_10
  · exact hv.symm ▸ k154_11
  · exact hv.symm ▸ k154_12
  · exact hv.symm ▸ k154_13
#print axioms close154
end AK3.Cost13.Batch
