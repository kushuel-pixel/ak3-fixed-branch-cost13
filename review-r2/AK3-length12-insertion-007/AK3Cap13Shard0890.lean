import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix890 : List Int := [6,6,6,6,1,6]
private def w890_0 : List Int := [6,-1,-6,-1,-6,-1,6,6,6,6,1,6]
private theorem k890_0 : ClosedSkeleton12 w890_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w890_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w890_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w890_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w890_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w890_0 28 (by decide +kernel))
private def w890_1 : List Int := [6,-1,6,-1,-6,-1,6,6,6,6,1,6]
private theorem k890_1 : ClosedSkeleton12 w890_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w890_2 : List Int := [1,6,-1,-1,6,-1,6,6,6,6,1,6]
private theorem k890_2 : ClosedSkeleton12 w890_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w890_3 : List Int := [-6,-6,1,6,6,-1,6,6,6,6,1,6]
private theorem k890_3 : ClosedSkeleton12 w890_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w890_4 : List Int := [6,-1,-1,-6,1,1,6,6,6,6,1,6]
private theorem k890_4 : ClosedSkeleton12 w890_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w890_5 : List Int := [-6,-1,-6,-1,-6,1,6,6,6,6,1,6]
private theorem k890_5 : ClosedSkeleton12 w890_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w890_6 : List Int := [-1,6,1,1,-6,1,6,6,6,6,1,6]
private theorem k890_6 : ClosedSkeleton12 w890_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w890_7 : List Int := [1,6,1,1,6,1,6,6,6,6,1,6]
private theorem k890_7 : ClosedSkeleton12 w890_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w890_8 : List Int := [6,1,6,1,6,1,6,6,6,6,1,6]
private theorem k890_8 : ClosedSkeleton12 w890_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w890_9 : List Int := [-6,1,-6,-6,-1,6,6,6,6,6,1,6]
private theorem k890_9 : ClosedSkeleton12 w890_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w890_10 : List Int := [-1,-6,-1,6,-1,6,6,6,6,6,1,6]
private theorem k890_10 : ClosedSkeleton12 w890_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w890_11 : List Int := [-6,1,-6,-6,1,6,6,6,6,6,1,6]
private theorem k890_11 : ClosedSkeleton12 w890_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w890_12 : List Int := [-1,-6,-1,6,1,6,6,6,6,6,1,6]
private theorem k890_12 : ClosedSkeleton12 w890_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w890_13 : List Int := [6,6,-1,-1,6,6,6,6,6,6,1,6]
private theorem k890_13 : ClosedSkeleton12 w890_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w890_14 : List Int := [-1,6,6,-1,6,6,6,6,6,6,1,6]
private theorem k890_14 : ClosedSkeleton12 w890_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket890 : List (List Int) := [w890_0,w890_1,w890_2,w890_3,w890_4,w890_5,w890_6,w890_7,w890_8,w890_9,w890_10,w890_11,w890_12,w890_13,w890_14]
private theorem cov890 : dfaShardWords suffix890 6 = bucket890 := by decide +kernel
theorem close890 (v : List Int) (hv : v ∈ dfaShardWords suffix890 6) : ClosedSkeleton12 v := by
  rw [cov890] at hv
  simp only [bucket890,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k890_0
  · exact hv.symm ▸ k890_1
  · exact hv.symm ▸ k890_2
  · exact hv.symm ▸ k890_3
  · exact hv.symm ▸ k890_4
  · exact hv.symm ▸ k890_5
  · exact hv.symm ▸ k890_6
  · exact hv.symm ▸ k890_7
  · exact hv.symm ▸ k890_8
  · exact hv.symm ▸ k890_9
  · exact hv.symm ▸ k890_10
  · exact hv.symm ▸ k890_11
  · exact hv.symm ▸ k890_12
  · exact hv.symm ▸ k890_13
  · exact hv.symm ▸ k890_14
#print axioms close890
end AK3.Cost13.Batch
