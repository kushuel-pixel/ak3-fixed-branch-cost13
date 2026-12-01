import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix501 : List Int := [-1,-6,-6,-1,-1,-6]
private def w501_0 : List Int := [6,-1,-6,-1,-6,-1,-1,-6,-6,-1,-1,-6]
private theorem k501_0 : ClosedSkeleton12 w501_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w501_1 : List Int := [6,-1,6,-1,-6,-1,-1,-6,-6,-1,-1,-6]
private theorem k501_1 : ClosedSkeleton12 w501_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w501_2 : List Int := [1,6,-1,-1,6,-1,-1,-6,-6,-1,-1,-6]
private theorem k501_2 : ClosedSkeleton12 w501_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w501_3 : List Int := [-6,-6,1,6,6,-1,-1,-6,-6,-1,-1,-6]
private theorem k501_3 : ClosedSkeleton12 w501_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w501_4 : List Int := [-6,1,1,1,1,-6,-1,-6,-6,-1,-1,-6]
private theorem k501_4 : ClosedSkeleton12 w501_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w501_5 : List Int := [1,1,-6,1,1,-6,-1,-6,-6,-1,-1,-6]
private theorem k501_5 : ClosedSkeleton12 w501_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w501_6 : List Int := [-6,1,-6,-6,-1,6,-1,-6,-6,-1,-1,-6]
private theorem k501_6 : ClosedSkeleton12 w501_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w501_7 : List Int := [-1,-6,-1,6,-1,6,-1,-6,-6,-1,-1,-6]
private theorem k501_7 : ClosedSkeleton12 w501_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w501_8 : List Int := [-6,1,-6,-6,1,6,-1,-6,-6,-1,-1,-6]
private theorem k501_8 : ClosedSkeleton12 w501_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w501_9 : List Int := [-1,-6,-1,6,1,6,-1,-6,-6,-1,-1,-6]
private theorem k501_9 : ClosedSkeleton12 w501_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w501_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w501_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w501_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w501_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w501_9 28 (by decide +kernel))
private def w501_10 : List Int := [6,6,-1,-1,6,6,-1,-6,-6,-1,-1,-6]
private theorem k501_10 : ClosedSkeleton12 w501_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w501_11 : List Int := [-1,6,6,-1,6,6,-1,-6,-6,-1,-1,-6]
private theorem k501_11 : ClosedSkeleton12 w501_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket501 : List (List Int) := [w501_0,w501_1,w501_2,w501_3,w501_4,w501_5,w501_6,w501_7,w501_8,w501_9,w501_10,w501_11]
private theorem cov501 : dfaShardWords suffix501 6 = bucket501 := by decide +kernel
theorem close501 (v : List Int) (hv : v ∈ dfaShardWords suffix501 6) : ClosedSkeleton12 v := by
  rw [cov501] at hv
  simp only [bucket501,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k501_0
  · exact hv.symm ▸ k501_1
  · exact hv.symm ▸ k501_2
  · exact hv.symm ▸ k501_3
  · exact hv.symm ▸ k501_4
  · exact hv.symm ▸ k501_5
  · exact hv.symm ▸ k501_6
  · exact hv.symm ▸ k501_7
  · exact hv.symm ▸ k501_8
  · exact hv.symm ▸ k501_9
  · exact hv.symm ▸ k501_10
  · exact hv.symm ▸ k501_11
#print axioms close501
end AK3.Cost13.Batch
