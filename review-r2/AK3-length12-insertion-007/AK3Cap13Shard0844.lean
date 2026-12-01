import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix844 : List Int := [1,6,-1,-6,1,6]
private def w844_0 : List Int := [-1,-6,1,1,1,1,1,6,-1,-6,1,6]
private theorem k844_0 : ClosedSkeleton12 w844_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w844_1 : List Int := [-6,-6,-6,-1,-6,1,1,6,-1,-6,1,6]
private theorem k844_1 : ClosedSkeleton12 w844_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w844_2 : List Int := [6,6,6,-1,-6,1,1,6,-1,-6,1,6]
private theorem k844_2 : ClosedSkeleton12 w844_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w844_3 : List Int := [-6,-1,-6,-6,-6,1,1,6,-1,-6,1,6]
private theorem k844_3 : ClosedSkeleton12 w844_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w844_4 : List Int := [-6,-1,6,6,6,1,1,6,-1,-6,1,6]
private theorem k844_4 : ClosedSkeleton12 w844_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w844_5 : List Int := [-6,1,1,6,1,-6,1,6,-1,-6,1,6]
private theorem k844_5 : ClosedSkeleton12 w844_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w844_6 : List Int := [6,-1,-6,1,-6,-6,1,6,-1,-6,1,6]
private theorem k844_6 : ClosedSkeleton12 w844_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w844_7 : List Int := [6,-1,6,1,-6,-6,1,6,-1,-6,1,6]
private theorem k844_7 : ClosedSkeleton12 w844_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w844_8 : List Int := [-6,-6,-1,-1,-1,6,1,6,-1,-6,1,6]
private theorem k844_8 : ClosedSkeleton12 w844_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w844_9 : List Int := [-6,-6,1,1,1,6,1,6,-1,-6,1,6]
private theorem k844_9 : ClosedSkeleton12 w844_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w844_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w844_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w844_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w844_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w844_9 28 (by decide +kernel))
private def w844_10 : List Int := [6,1,1,-6,1,6,1,6,-1,-6,1,6]
private theorem k844_10 : ClosedSkeleton12 w844_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w844_11 : List Int := [6,1,1,6,1,6,1,6,-1,-6,1,6]
private theorem k844_11 : ClosedSkeleton12 w844_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w844_12 : List Int := [-6,-1,6,1,6,6,1,6,-1,-6,1,6]
private theorem k844_12 : ClosedSkeleton12 w844_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket844 : List (List Int) := [w844_0,w844_1,w844_2,w844_3,w844_4,w844_5,w844_6,w844_7,w844_8,w844_9,w844_10,w844_11,w844_12]
private theorem cov844 : dfaShardWords suffix844 6 = bucket844 := by decide +kernel
theorem close844 (v : List Int) (hv : v ∈ dfaShardWords suffix844 6) : ClosedSkeleton12 v := by
  rw [cov844] at hv
  simp only [bucket844,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k844_0
  · exact hv.symm ▸ k844_1
  · exact hv.symm ▸ k844_2
  · exact hv.symm ▸ k844_3
  · exact hv.symm ▸ k844_4
  · exact hv.symm ▸ k844_5
  · exact hv.symm ▸ k844_6
  · exact hv.symm ▸ k844_7
  · exact hv.symm ▸ k844_8
  · exact hv.symm ▸ k844_9
  · exact hv.symm ▸ k844_10
  · exact hv.symm ▸ k844_11
  · exact hv.symm ▸ k844_12
#print axioms close844
end AK3.Cost13.Batch
