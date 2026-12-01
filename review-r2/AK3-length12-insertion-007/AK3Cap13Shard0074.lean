import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix74 : List Int := [6,-1,6,6,-1,-1]
private def w74_0 : List Int := [6,-1,-1,-1,-1,-1,6,-1,6,6,-1,-1]
private theorem k74_0 : ClosedSkeleton12 w74_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w74_1 : List Int := [-1,-6,1,-6,-1,-1,6,-1,6,6,-1,-1]
private theorem k74_1 : ClosedSkeleton12 w74_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w74_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w74_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w74_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w74_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w74_1 28 (by decide +kernel))
private def w74_2 : List Int := [-6,-6,1,1,-6,-1,6,-1,6,6,-1,-1]
private theorem k74_2 : ClosedSkeleton12 w74_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w74_3 : List Int := [6,1,1,-6,-6,-1,6,-1,6,6,-1,-1]
private theorem k74_3 : ClosedSkeleton12 w74_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w74_4 : List Int := [-6,-6,1,1,6,-1,6,-1,6,6,-1,-1]
private theorem k74_4 : ClosedSkeleton12 w74_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w74_5 : List Int := [6,1,1,6,6,-1,6,-1,6,6,-1,-1]
private theorem k74_5 : ClosedSkeleton12 w74_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w74_6 : List Int := [6,-1,-6,-6,1,1,6,-1,6,6,-1,-1]
private theorem k74_6 : ClosedSkeleton12 w74_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w74_7 : List Int := [6,-1,6,6,1,1,6,-1,6,6,-1,-1]
private theorem k74_7 : ClosedSkeleton12 w74_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w74_8 : List Int := [-1,6,6,1,-6,1,6,-1,6,6,-1,-1]
private theorem k74_8 : ClosedSkeleton12 w74_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w74_9 : List Int := [-6,-6,-6,-6,-6,1,6,-1,6,6,-1,-1]
private theorem k74_9 : ClosedSkeleton12 w74_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w74_10 : List Int := [-6,1,-6,-1,-1,6,6,-1,6,6,-1,-1]
private theorem k74_10 : ClosedSkeleton12 w74_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w74_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w74_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w74_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w74_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w74_10 28 (by decide +kernel))
private def w74_11 : List Int := [6,6,1,-6,1,6,6,-1,6,6,-1,-1]
private theorem k74_11 : ClosedSkeleton12 w74_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w74_12 : List Int := [-1,-1,6,1,6,6,6,-1,6,6,-1,-1]
private theorem k74_12 : ClosedSkeleton12 w74_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket74 : List (List Int) := [w74_0,w74_1,w74_2,w74_3,w74_4,w74_5,w74_6,w74_7,w74_8,w74_9,w74_10,w74_11,w74_12]
private theorem cov74 : dfaShardWords suffix74 6 = bucket74 := by decide +kernel
theorem close74 (v : List Int) (hv : v ∈ dfaShardWords suffix74 6) : ClosedSkeleton12 v := by
  rw [cov74] at hv
  simp only [bucket74,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k74_0
  · exact hv.symm ▸ k74_1
  · exact hv.symm ▸ k74_2
  · exact hv.symm ▸ k74_3
  · exact hv.symm ▸ k74_4
  · exact hv.symm ▸ k74_5
  · exact hv.symm ▸ k74_6
  · exact hv.symm ▸ k74_7
  · exact hv.symm ▸ k74_8
  · exact hv.symm ▸ k74_9
  · exact hv.symm ▸ k74_10
  · exact hv.symm ▸ k74_11
  · exact hv.symm ▸ k74_12
#print axioms close74
end AK3.Cost13.Batch
