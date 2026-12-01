import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix750 : List Int := [1,1,6,-1,-1,6]
private def w750_0 : List Int := [6,1,-6,1,1,1,1,1,6,-1,-1,6]
private theorem k750_0 : ClosedSkeleton12 w750_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w750_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w750_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w750_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w750_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w750_0 28 (by decide +kernel))
private def w750_1 : List Int := [1,1,-6,-1,-6,1,1,1,6,-1,-1,6]
private theorem k750_1 : ClosedSkeleton12 w750_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w750_2 : List Int := [-1,-6,-1,6,6,1,1,1,6,-1,-1,6]
private theorem k750_2 : ClosedSkeleton12 w750_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w750_3 : List Int := [6,1,1,-6,-1,-6,1,1,6,-1,-1,6]
private theorem k750_3 : ClosedSkeleton12 w750_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w750_4 : List Int := [6,1,1,6,-1,-6,1,1,6,-1,-1,6]
private theorem k750_4 : ClosedSkeleton12 w750_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w750_5 : List Int := [6,6,6,6,1,-6,1,1,6,-1,-1,6]
private theorem k750_5 : ClosedSkeleton12 w750_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w750_6 : List Int := [1,6,-1,-1,-6,-6,1,1,6,-1,-1,6]
private theorem k750_6 : ClosedSkeleton12 w750_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w750_7 : List Int := [1,-6,-6,-1,-1,6,1,1,6,-1,-1,6]
private theorem k750_7 : ClosedSkeleton12 w750_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w750_8 : List Int := [-1,-1,-6,-6,1,6,1,1,6,-1,-1,6]
private theorem k750_8 : ClosedSkeleton12 w750_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w750_9 : List Int := [6,-1,-6,-1,6,6,1,1,6,-1,-1,6]
private theorem k750_9 : ClosedSkeleton12 w750_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w750_10 : List Int := [6,-1,6,-1,6,6,1,1,6,-1,-1,6]
private theorem k750_10 : ClosedSkeleton12 w750_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket750 : List (List Int) := [w750_0,w750_1,w750_2,w750_3,w750_4,w750_5,w750_6,w750_7,w750_8,w750_9,w750_10]
private theorem cov750 : dfaShardWords suffix750 6 = bucket750 := by decide +kernel
theorem close750 (v : List Int) (hv : v ∈ dfaShardWords suffix750 6) : ClosedSkeleton12 v := by
  rw [cov750] at hv
  simp only [bucket750,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k750_0
  · exact hv.symm ▸ k750_1
  · exact hv.symm ▸ k750_2
  · exact hv.symm ▸ k750_3
  · exact hv.symm ▸ k750_4
  · exact hv.symm ▸ k750_5
  · exact hv.symm ▸ k750_6
  · exact hv.symm ▸ k750_7
  · exact hv.symm ▸ k750_8
  · exact hv.symm ▸ k750_9
  · exact hv.symm ▸ k750_10
#print axioms close750
end AK3.Cost13.Batch
