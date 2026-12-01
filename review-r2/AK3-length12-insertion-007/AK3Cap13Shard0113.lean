import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix113 : List Int := [-6,-6,1,1,-6,-1]
private def w113_0 : List Int := [-1,-6,-1,-6,-1,-1,-6,-6,1,1,-6,-1]
private theorem k113_0 : ClosedSkeleton12 w113_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w113_1 : List Int := [-6,1,6,6,-1,-1,-6,-6,1,1,-6,-1]
private theorem k113_1 : ClosedSkeleton12 w113_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w113_2 : List Int := [-1,-6,-6,-1,-6,-1,-6,-6,1,1,-6,-1]
private theorem k113_2 : ClosedSkeleton12 w113_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w113_3 : List Int := [1,-6,-6,-1,6,-1,-6,-6,1,1,-6,-1]
private theorem k113_3 : ClosedSkeleton12 w113_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w113_4 : List Int := [-1,6,-1,-6,1,1,-6,-6,1,1,-6,-1]
private theorem k113_4 : ClosedSkeleton12 w113_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w113_5 : List Int := [1,6,-1,6,1,1,-6,-6,1,1,-6,-1]
private theorem k113_5 : ClosedSkeleton12 w113_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w113_6 : List Int := [6,6,-1,-1,-6,1,-6,-6,1,1,-6,-1]
private theorem k113_6 : ClosedSkeleton12 w113_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w113_7 : List Int := [-1,6,6,-1,-6,1,-6,-6,1,1,-6,-1]
private theorem k113_7 : ClosedSkeleton12 w113_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w113_8 : List Int := [-6,-1,-1,6,6,1,-6,-6,1,1,-6,-1]
private theorem k113_8 : ClosedSkeleton12 w113_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w113_9 : List Int := [-6,-6,-1,-6,-1,-6,-6,-6,1,1,-6,-1]
private theorem k113_9 : ClosedSkeleton12 w113_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w113_10 : List Int := [-6,-6,-1,6,-1,-6,-6,-6,1,1,-6,-1]
private theorem k113_10 : ClosedSkeleton12 w113_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w113_11 : List Int := [6,-1,-6,1,1,-6,-6,-6,1,1,-6,-1]
private theorem k113_11 : ClosedSkeleton12 w113_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w113_12 : List Int := [6,-1,6,1,1,-6,-6,-6,1,1,-6,-1]
private theorem k113_12 : ClosedSkeleton12 w113_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w113_13 : List Int := [-1,-1,-1,6,1,-6,-6,-6,1,1,-6,-1]
private theorem k113_13 : ClosedSkeleton12 w113_13 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w113_13 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w113_13 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w113_13 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w113_13 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w113_13 28 (by decide +kernel))
private def w113_14 : List Int := [1,1,1,6,1,-6,-6,-6,1,1,-6,-1]
private theorem k113_14 : ClosedSkeleton12 w113_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w113_15 : List Int := [-1,-1,6,1,-6,-6,-6,-6,1,1,-6,-1]
private theorem k113_15 : ClosedSkeleton12 w113_15 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w113_16 : List Int := [6,1,-6,-6,-6,-6,-6,-6,1,1,-6,-1]
private theorem k113_16 : ClosedSkeleton12 w113_16 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket113 : List (List Int) := [w113_0,w113_1,w113_2,w113_3,w113_4,w113_5,w113_6,w113_7,w113_8,w113_9,w113_10,w113_11,w113_12,w113_13,w113_14,w113_15,w113_16]
private theorem cov113 : dfaShardWords suffix113 6 = bucket113 := by decide +kernel
theorem close113 (v : List Int) (hv : v ∈ dfaShardWords suffix113 6) : ClosedSkeleton12 v := by
  rw [cov113] at hv
  simp only [bucket113,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k113_0
  · exact hv.symm ▸ k113_1
  · exact hv.symm ▸ k113_2
  · exact hv.symm ▸ k113_3
  · exact hv.symm ▸ k113_4
  · exact hv.symm ▸ k113_5
  · exact hv.symm ▸ k113_6
  · exact hv.symm ▸ k113_7
  · exact hv.symm ▸ k113_8
  · exact hv.symm ▸ k113_9
  · exact hv.symm ▸ k113_10
  · exact hv.symm ▸ k113_11
  · exact hv.symm ▸ k113_12
  · exact hv.symm ▸ k113_13
  · exact hv.symm ▸ k113_14
  · exact hv.symm ▸ k113_15
  · exact hv.symm ▸ k113_16
#print axioms close113
end AK3.Cost13.Batch
