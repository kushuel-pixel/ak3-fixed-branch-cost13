import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix125 : List Int := [-6,-6,-6,1,-6,-1]
private def w125_0 : List Int := [-6,-6,-1,-1,-1,-1,-6,-6,-6,1,-6,-1]
private theorem k125_0 : ClosedSkeleton12 w125_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w125_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w125_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w125_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w125_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w125_0 28 (by decide +kernel))
private def w125_1 : List Int := [-1,-6,-1,-1,-6,-1,-6,-6,-6,1,-6,-1]
private theorem k125_1 : ClosedSkeleton12 w125_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w125_2 : List Int := [-1,-1,-1,-6,-6,-1,-6,-6,-6,1,-6,-1]
private theorem k125_2 : ClosedSkeleton12 w125_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w125_3 : List Int := [1,1,1,-6,-6,-1,-6,-6,-6,1,-6,-1]
private theorem k125_3 : ClosedSkeleton12 w125_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w125_4 : List Int := [-6,-1,6,1,6,-1,-6,-6,-6,1,-6,-1]
private theorem k125_4 : ClosedSkeleton12 w125_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w125_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w125_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w125_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w125_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w125_4 28 (by decide +kernel))
private def w125_5 : List Int := [6,6,6,6,1,1,-6,-6,-6,1,-6,-1]
private theorem k125_5 : ClosedSkeleton12 w125_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w125_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w125_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w125_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w125_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w125_5 28 (by decide +kernel))
private def w125_6 : List Int := [1,6,-1,-1,-6,1,-6,-6,-6,1,-6,-1]
private theorem k125_6 : ClosedSkeleton12 w125_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w125_7 : List Int := [-6,1,-6,1,6,1,-6,-6,-6,1,-6,-1]
private theorem k125_7 : ClosedSkeleton12 w125_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w125_8 : List Int := [6,-1,-1,-1,-1,-6,-6,-6,-6,1,-6,-1]
private theorem k125_8 : ClosedSkeleton12 w125_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w125_9 : List Int := [-1,-6,1,-6,-1,-6,-6,-6,-6,1,-6,-1]
private theorem k125_9 : ClosedSkeleton12 w125_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w125_10 : List Int := [1,6,1,-6,1,-6,-6,-6,-6,1,-6,-1]
private theorem k125_10 : ClosedSkeleton12 w125_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w125_11 : List Int := [-6,-6,1,1,-6,-6,-6,-6,-6,1,-6,-1]
private theorem k125_11 : ClosedSkeleton12 w125_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w125_12 : List Int := [6,1,1,-6,-6,-6,-6,-6,-6,1,-6,-1]
private theorem k125_12 : ClosedSkeleton12 w125_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket125 : List (List Int) := [w125_0,w125_1,w125_2,w125_3,w125_4,w125_5,w125_6,w125_7,w125_8,w125_9,w125_10,w125_11,w125_12]
private theorem cov125 : dfaShardWords suffix125 6 = bucket125 := by decide +kernel
theorem close125 (v : List Int) (hv : v ∈ dfaShardWords suffix125 6) : ClosedSkeleton12 v := by
  rw [cov125] at hv
  simp only [bucket125,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k125_0
  · exact hv.symm ▸ k125_1
  · exact hv.symm ▸ k125_2
  · exact hv.symm ▸ k125_3
  · exact hv.symm ▸ k125_4
  · exact hv.symm ▸ k125_5
  · exact hv.symm ▸ k125_6
  · exact hv.symm ▸ k125_7
  · exact hv.symm ▸ k125_8
  · exact hv.symm ▸ k125_9
  · exact hv.symm ▸ k125_10
  · exact hv.symm ▸ k125_11
  · exact hv.symm ▸ k125_12
#print axioms close125
end AK3.Cost13.Batch
