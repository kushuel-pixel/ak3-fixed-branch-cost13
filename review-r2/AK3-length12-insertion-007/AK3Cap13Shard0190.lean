import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix190 : List Int := [-6,1,1,1,6,-1]
private def w190_0 : List Int := [-1,-1,-1,-1,-1,-1,-6,1,1,1,6,-1]
private theorem k190_0 : ClosedSkeleton12 w190_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w190_1 : List Int := [-6,1,1,6,-1,-1,-6,1,1,1,6,-1]
private theorem k190_1 : ClosedSkeleton12 w190_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w190_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w190_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w190_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w190_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w190_1 28 (by decide +kernel))
private def w190_2 : List Int := [6,1,6,-1,-6,-1,-6,1,1,1,6,-1]
private theorem k190_2 : ClosedSkeleton12 w190_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w190_3 : List Int := [1,-6,-1,-1,6,-1,-6,1,1,1,6,-1]
private theorem k190_3 : ClosedSkeleton12 w190_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w190_4 : List Int := [1,-6,1,1,6,-1,-6,1,1,1,6,-1]
private theorem k190_4 : ClosedSkeleton12 w190_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w190_5 : List Int := [1,1,1,1,1,1,-6,1,1,1,6,-1]
private theorem k190_5 : ClosedSkeleton12 w190_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w190_6 : List Int := [6,6,-1,-6,-6,1,-6,1,1,1,6,-1]
private theorem k190_6 : ClosedSkeleton12 w190_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w190_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w190_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w190_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w190_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w190_6 28 (by decide +kernel))
private def w190_7 : List Int := [1,6,1,-6,-1,-6,-6,1,1,1,6,-1]
private theorem k190_7 : ClosedSkeleton12 w190_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w190_8 : List Int := [6,-1,-6,-6,1,-6,-6,1,1,1,6,-1]
private theorem k190_8 : ClosedSkeleton12 w190_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w190_9 : List Int := [6,-1,6,6,1,-6,-6,1,1,1,6,-1]
private theorem k190_9 : ClosedSkeleton12 w190_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w190_10 : List Int := [-1,6,6,1,-6,-6,-6,1,1,1,6,-1]
private theorem k190_10 : ClosedSkeleton12 w190_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w190_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w190_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w190_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w190_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w190_10 28 (by decide +kernel))
private def w190_11 : List Int := [-6,-6,-6,-6,-6,-6,-6,1,1,1,6,-1]
private theorem k190_11 : ClosedSkeleton12 w190_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket190 : List (List Int) := [w190_0,w190_1,w190_2,w190_3,w190_4,w190_5,w190_6,w190_7,w190_8,w190_9,w190_10,w190_11]
private theorem cov190 : dfaShardWords suffix190 6 = bucket190 := by decide +kernel
theorem close190 (v : List Int) (hv : v ∈ dfaShardWords suffix190 6) : ClosedSkeleton12 v := by
  rw [cov190] at hv
  simp only [bucket190,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k190_0
  · exact hv.symm ▸ k190_1
  · exact hv.symm ▸ k190_2
  · exact hv.symm ▸ k190_3
  · exact hv.symm ▸ k190_4
  · exact hv.symm ▸ k190_5
  · exact hv.symm ▸ k190_6
  · exact hv.symm ▸ k190_7
  · exact hv.symm ▸ k190_8
  · exact hv.symm ▸ k190_9
  · exact hv.symm ▸ k190_10
  · exact hv.symm ▸ k190_11
#print axioms close190
end AK3.Cost13.Batch
