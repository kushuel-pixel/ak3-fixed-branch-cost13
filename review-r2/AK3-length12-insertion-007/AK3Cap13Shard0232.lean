import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix232 : List Int := [1,6,1,6,6,-1]
private def w232_0 : List Int := [-6,-6,1,1,1,1,1,6,1,6,6,-1]
private theorem k232_0 : ClosedSkeleton12 w232_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w232_1 : List Int := [6,1,1,-6,1,1,1,6,1,6,6,-1]
private theorem k232_1 : ClosedSkeleton12 w232_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w232_2 : List Int := [6,1,1,6,1,1,1,6,1,6,6,-1]
private theorem k232_2 : ClosedSkeleton12 w232_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w232_3 : List Int := [-1,-6,-1,-1,-6,1,1,6,1,6,6,-1]
private theorem k232_3 : ClosedSkeleton12 w232_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w232_4 : List Int := [-1,-1,-1,-6,-6,1,1,6,1,6,6,-1]
private theorem k232_4 : ClosedSkeleton12 w232_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w232_5 : List Int := [1,1,1,-6,-6,1,1,6,1,6,6,-1]
private theorem k232_5 : ClosedSkeleton12 w232_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w232_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w232_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w232_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w232_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w232_5 28 (by decide +kernel))
private def w232_6 : List Int := [-6,-1,6,1,6,1,1,6,1,6,6,-1]
private theorem k232_6 : ClosedSkeleton12 w232_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w232_7 : List Int := [-1,-1,6,-1,-1,-6,1,6,1,6,6,-1]
private theorem k232_7 : ClosedSkeleton12 w232_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w232_8 : List Int := [-1,6,-1,6,-1,-6,1,6,1,6,6,-1]
private theorem k232_8 : ClosedSkeleton12 w232_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w232_9 : List Int := [1,-6,-1,-6,1,-6,1,6,1,6,6,-1]
private theorem k232_9 : ClosedSkeleton12 w232_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w232_10 : List Int := [1,-6,1,-6,1,-6,1,6,1,6,6,-1]
private theorem k232_10 : ClosedSkeleton12 w232_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w232_11 : List Int := [6,-1,-1,-6,-6,-6,1,6,1,6,6,-1]
private theorem k232_11 : ClosedSkeleton12 w232_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w232_12 : List Int := [-1,6,-1,-6,-1,6,1,6,1,6,6,-1]
private theorem k232_12 : ClosedSkeleton12 w232_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w232_13 : List Int := [1,6,-1,6,-1,6,1,6,1,6,6,-1]
private theorem k232_13 : ClosedSkeleton12 w232_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w232_14 : List Int := [-1,-6,-1,-6,1,6,1,6,1,6,6,-1]
private theorem k232_14 : ClosedSkeleton12 w232_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w232_15 : List Int := [-6,1,6,6,1,6,1,6,1,6,6,-1]
private theorem k232_15 : ClosedSkeleton12 w232_15 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w232_15 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w232_15 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w232_15 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w232_15 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w232_15 28 (by decide +kernel))
private def w232_16 : List Int := [1,-6,-6,1,6,6,1,6,1,6,6,-1]
private theorem k232_16 : ClosedSkeleton12 w232_16 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w232_17 : List Int := [6,-1,-1,6,6,6,1,6,1,6,6,-1]
private theorem k232_17 : ClosedSkeleton12 w232_17 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket232 : List (List Int) := [w232_0,w232_1,w232_2,w232_3,w232_4,w232_5,w232_6,w232_7,w232_8,w232_9,w232_10,w232_11,w232_12,w232_13,w232_14,w232_15,w232_16,w232_17]
private theorem cov232 : dfaShardWords suffix232 6 = bucket232 := by decide +kernel
theorem close232 (v : List Int) (hv : v ∈ dfaShardWords suffix232 6) : ClosedSkeleton12 v := by
  rw [cov232] at hv
  simp only [bucket232,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k232_0
  · exact hv.symm ▸ k232_1
  · exact hv.symm ▸ k232_2
  · exact hv.symm ▸ k232_3
  · exact hv.symm ▸ k232_4
  · exact hv.symm ▸ k232_5
  · exact hv.symm ▸ k232_6
  · exact hv.symm ▸ k232_7
  · exact hv.symm ▸ k232_8
  · exact hv.symm ▸ k232_9
  · exact hv.symm ▸ k232_10
  · exact hv.symm ▸ k232_11
  · exact hv.symm ▸ k232_12
  · exact hv.symm ▸ k232_13
  · exact hv.symm ▸ k232_14
  · exact hv.symm ▸ k232_15
  · exact hv.symm ▸ k232_16
  · exact hv.symm ▸ k232_17
#print axioms close232
end AK3.Cost13.Batch
