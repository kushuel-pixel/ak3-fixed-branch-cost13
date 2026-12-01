import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix460 : List Int := [-6,-1,-1,6,6,1]
private def w460_0 : List Int := [1,6,1,6,-1,-1,-6,-1,-1,6,6,1]
private theorem k460_0 : ClosedSkeleton12 w460_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w460_1 : List Int := [6,1,6,6,-1,-1,-6,-1,-1,6,6,1]
private theorem k460_1 : ClosedSkeleton12 w460_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w460_2 : List Int := [6,6,-1,-1,-6,-1,-6,-1,-1,6,6,1]
private theorem k460_2 : ClosedSkeleton12 w460_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w460_3 : List Int := [-1,6,6,-1,-6,-1,-6,-1,-1,6,6,1]
private theorem k460_3 : ClosedSkeleton12 w460_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w460_4 : List Int := [-6,-1,-1,6,6,-1,-6,-1,-1,6,6,1]
private theorem k460_4 : ClosedSkeleton12 w460_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w460_5 : List Int := [-1,-6,-1,-6,1,1,-6,-1,-1,6,6,1]
private theorem k460_5 : ClosedSkeleton12 w460_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w460_6 : List Int := [-6,1,6,6,1,1,-6,-1,-1,6,6,1]
private theorem k460_6 : ClosedSkeleton12 w460_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w460_7 : List Int := [-6,-6,-1,-1,-6,1,-6,-1,-1,6,6,1]
private theorem k460_7 : ClosedSkeleton12 w460_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w460_8 : List Int := [1,-6,-6,1,6,1,-6,-1,-1,6,6,1]
private theorem k460_8 : ClosedSkeleton12 w460_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w460_9 : List Int := [6,-1,-1,6,6,1,-6,-1,-1,6,6,1]
private theorem k460_9 : ClosedSkeleton12 w460_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w460_10 : List Int := [6,6,-1,-6,-1,-6,-6,-1,-1,6,6,1]
private theorem k460_10 : ClosedSkeleton12 w460_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w460_11 : List Int := [-6,-1,-6,1,1,-6,-6,-1,-1,6,6,1]
private theorem k460_11 : ClosedSkeleton12 w460_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w460_12 : List Int := [-1,-1,6,-1,-6,-6,-6,-1,-1,6,6,1]
private theorem k460_12 : ClosedSkeleton12 w460_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w460_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w460_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w460_12 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w460_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w460_12 28 (by decide +kernel))
def bucket460 : List (List Int) := [w460_0,w460_1,w460_2,w460_3,w460_4,w460_5,w460_6,w460_7,w460_8,w460_9,w460_10,w460_11,w460_12]
private theorem cov460 : dfaShardWords suffix460 6 = bucket460 := by decide +kernel
theorem close460 (v : List Int) (hv : v ∈ dfaShardWords suffix460 6) : ClosedSkeleton12 v := by
  rw [cov460] at hv
  simp only [bucket460,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k460_0
  · exact hv.symm ▸ k460_1
  · exact hv.symm ▸ k460_2
  · exact hv.symm ▸ k460_3
  · exact hv.symm ▸ k460_4
  · exact hv.symm ▸ k460_5
  · exact hv.symm ▸ k460_6
  · exact hv.symm ▸ k460_7
  · exact hv.symm ▸ k460_8
  · exact hv.symm ▸ k460_9
  · exact hv.symm ▸ k460_10
  · exact hv.symm ▸ k460_11
  · exact hv.symm ▸ k460_12
#print axioms close460
end AK3.Cost13.Batch
