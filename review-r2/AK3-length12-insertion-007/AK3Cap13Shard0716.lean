import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix716 : List Int := [-6,-6,1,-6,-6,-6]
private def w716_0 : List Int := [1,6,6,-1,-1,-1,-6,-6,1,-6,-6,-6]
private theorem k716_0 : ClosedSkeleton12 w716_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w716_1 : List Int := [-1,-1,6,6,-1,-1,-6,-6,1,-6,-6,-6]
private theorem k716_1 : ClosedSkeleton12 w716_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w716_2 : List Int := [-6,-1,6,-1,-6,-1,-6,-6,1,-6,-6,-6]
private theorem k716_2 : ClosedSkeleton12 w716_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w716_3 : List Int := [1,-6,-6,-6,-6,-1,-6,-6,1,-6,-6,-6]
private theorem k716_3 : ClosedSkeleton12 w716_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w716_4 : List Int := [6,1,6,-1,6,-1,-6,-6,1,-6,-6,-6]
private theorem k716_4 : ClosedSkeleton12 w716_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w716_5 : List Int := [1,6,6,1,1,1,-6,-6,1,-6,-6,-6]
private theorem k716_5 : ClosedSkeleton12 w716_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w716_6 : List Int := [-1,-1,6,6,1,1,-6,-6,1,-6,-6,-6]
private theorem k716_6 : ClosedSkeleton12 w716_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w716_7 : List Int := [-6,-1,6,-1,-6,1,-6,-6,1,-6,-6,-6]
private theorem k716_7 : ClosedSkeleton12 w716_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w716_8 : List Int := [1,-6,-6,-6,-6,1,-6,-6,1,-6,-6,-6]
private theorem k716_8 : ClosedSkeleton12 w716_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w716_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w716_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w716_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w716_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w716_8 28 (by decide +kernel))
private def w716_9 : List Int := [6,1,6,-1,6,1,-6,-6,1,-6,-6,-6]
private theorem k716_9 : ClosedSkeleton12 w716_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w716_10 : List Int := [-6,-6,-6,-1,-1,-6,-6,-6,1,-6,-6,-6]
private theorem k716_10 : ClosedSkeleton12 w716_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w716_11 : List Int := [6,6,6,-1,-1,-6,-6,-6,1,-6,-6,-6]
private theorem k716_11 : ClosedSkeleton12 w716_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w716_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w716_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w716_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w716_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w716_11 28 (by decide +kernel))
private def w716_12 : List Int := [-6,-1,-6,-6,-1,-6,-6,-6,1,-6,-6,-6]
private theorem k716_12 : ClosedSkeleton12 w716_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w716_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w716_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w716_12 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w716_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w716_12 28 (by decide +kernel))
private def w716_13 : List Int := [-1,-6,1,6,1,-6,-6,-6,1,-6,-6,-6]
private theorem k716_13 : ClosedSkeleton12 w716_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w716_14 : List Int := [-1,-1,-6,-6,-6,-6,-6,-6,1,-6,-6,-6]
private theorem k716_14 : ClosedSkeleton12 w716_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket716 : List (List Int) := [w716_0,w716_1,w716_2,w716_3,w716_4,w716_5,w716_6,w716_7,w716_8,w716_9,w716_10,w716_11,w716_12,w716_13,w716_14]
private theorem cov716 : dfaShardWords suffix716 6 = bucket716 := by decide +kernel
theorem close716 (v : List Int) (hv : v ∈ dfaShardWords suffix716 6) : ClosedSkeleton12 v := by
  rw [cov716] at hv
  simp only [bucket716,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k716_0
  · exact hv.symm ▸ k716_1
  · exact hv.symm ▸ k716_2
  · exact hv.symm ▸ k716_3
  · exact hv.symm ▸ k716_4
  · exact hv.symm ▸ k716_5
  · exact hv.symm ▸ k716_6
  · exact hv.symm ▸ k716_7
  · exact hv.symm ▸ k716_8
  · exact hv.symm ▸ k716_9
  · exact hv.symm ▸ k716_10
  · exact hv.symm ▸ k716_11
  · exact hv.symm ▸ k716_12
  · exact hv.symm ▸ k716_13
  · exact hv.symm ▸ k716_14
#print axioms close716
end AK3.Cost13.Batch
