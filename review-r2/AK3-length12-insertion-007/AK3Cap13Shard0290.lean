import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix290 : List Int := [6,-1,-6,-6,1,1]
private def w290_0 : List Int := [-1,6,-1,-6,-1,-1,6,-1,-6,-6,1,1]
private theorem k290_0 : ClosedSkeleton12 w290_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w290_1 : List Int := [1,6,-1,6,-1,-1,6,-1,-6,-6,1,1]
private theorem k290_1 : ClosedSkeleton12 w290_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w290_2 : List Int := [-6,-6,-1,-1,-6,-1,6,-1,-6,-6,1,1]
private theorem k290_2 : ClosedSkeleton12 w290_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w290_3 : List Int := [1,-6,-6,1,6,-1,6,-1,-6,-6,1,1]
private theorem k290_3 : ClosedSkeleton12 w290_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w290_4 : List Int := [6,-1,-1,6,6,-1,6,-1,-6,-6,1,1]
private theorem k290_4 : ClosedSkeleton12 w290_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w290_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w290_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w290_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w290_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w290_4 28 (by decide +kernel))
private def w290_5 : List Int := [1,6,1,6,1,1,6,-1,-6,-6,1,1]
private theorem k290_5 : ClosedSkeleton12 w290_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w290_6 : List Int := [6,1,6,6,1,1,6,-1,-6,-6,1,1]
private theorem k290_6 : ClosedSkeleton12 w290_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w290_7 : List Int := [-1,-6,-6,-1,-6,1,6,-1,-6,-6,1,1]
private theorem k290_7 : ClosedSkeleton12 w290_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w290_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w290_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w290_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w290_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w290_7 28 (by decide +kernel))
private def w290_8 : List Int := [1,-6,-6,-1,6,1,6,-1,-6,-6,1,1]
private theorem k290_8 : ClosedSkeleton12 w290_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w290_9 : List Int := [-6,1,6,-1,-1,6,6,-1,-6,-6,1,1]
private theorem k290_9 : ClosedSkeleton12 w290_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w290_10 : List Int := [6,6,1,6,-1,6,6,-1,-6,-6,1,1]
private theorem k290_10 : ClosedSkeleton12 w290_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w290_11 : List Int := [-6,1,6,1,1,6,6,-1,-6,-6,1,1]
private theorem k290_11 : ClosedSkeleton12 w290_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w290_12 : List Int := [6,6,1,6,1,6,6,-1,-6,-6,1,1]
private theorem k290_12 : ClosedSkeleton12 w290_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w290_13 : List Int := [1,1,-6,-1,6,6,6,-1,-6,-6,1,1]
private theorem k290_13 : ClosedSkeleton12 w290_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket290 : List (List Int) := [w290_0,w290_1,w290_2,w290_3,w290_4,w290_5,w290_6,w290_7,w290_8,w290_9,w290_10,w290_11,w290_12,w290_13]
private theorem cov290 : dfaShardWords suffix290 6 = bucket290 := by decide +kernel
theorem close290 (v : List Int) (hv : v ∈ dfaShardWords suffix290 6) : ClosedSkeleton12 v := by
  rw [cov290] at hv
  simp only [bucket290,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k290_0
  · exact hv.symm ▸ k290_1
  · exact hv.symm ▸ k290_2
  · exact hv.symm ▸ k290_3
  · exact hv.symm ▸ k290_4
  · exact hv.symm ▸ k290_5
  · exact hv.symm ▸ k290_6
  · exact hv.symm ▸ k290_7
  · exact hv.symm ▸ k290_8
  · exact hv.symm ▸ k290_9
  · exact hv.symm ▸ k290_10
  · exact hv.symm ▸ k290_11
  · exact hv.symm ▸ k290_12
  · exact hv.symm ▸ k290_13
#print axioms close290
end AK3.Cost13.Batch
