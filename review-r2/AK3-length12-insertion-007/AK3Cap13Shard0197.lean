import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix197 : List Int := [6,6,1,1,6,-1]
private def w197_0 : List Int := [-6,1,-6,-6,-1,-1,6,6,1,1,6,-1]
private theorem k197_0 : ClosedSkeleton12 w197_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w197_1 : List Int := [-1,-6,-1,6,-1,-1,6,6,1,1,6,-1]
private theorem k197_1 : ClosedSkeleton12 w197_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w197_2 : List Int := [-6,-1,-1,-6,-6,-1,6,6,1,1,6,-1]
private theorem k197_2 : ClosedSkeleton12 w197_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w197_3 : List Int := [6,6,-1,-1,6,-1,6,6,1,1,6,-1]
private theorem k197_3 : ClosedSkeleton12 w197_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w197_4 : List Int := [-1,6,6,-1,6,-1,6,6,1,1,6,-1]
private theorem k197_4 : ClosedSkeleton12 w197_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w197_5 : List Int := [-6,1,-6,-6,1,1,6,6,1,1,6,-1]
private theorem k197_5 : ClosedSkeleton12 w197_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w197_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w197_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w197_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w197_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w197_5 28 (by decide +kernel))
private def w197_6 : List Int := [-1,-6,-1,6,1,1,6,6,1,1,6,-1]
private theorem k197_6 : ClosedSkeleton12 w197_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w197_7 : List Int := [-6,-1,-1,-6,-6,1,6,6,1,1,6,-1]
private theorem k197_7 : ClosedSkeleton12 w197_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w197_8 : List Int := [6,6,-1,-1,6,1,6,6,1,1,6,-1]
private theorem k197_8 : ClosedSkeleton12 w197_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w197_9 : List Int := [-1,6,6,-1,6,1,6,6,1,1,6,-1]
private theorem k197_9 : ClosedSkeleton12 w197_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w197_10 : List Int := [-1,-1,-1,-6,1,6,6,6,1,1,6,-1]
private theorem k197_10 : ClosedSkeleton12 w197_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w197_11 : List Int := [1,1,1,-6,1,6,6,6,1,1,6,-1]
private theorem k197_11 : ClosedSkeleton12 w197_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w197_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w197_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w197_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w197_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w197_11 28 (by decide +kernel))
private def w197_12 : List Int := [-6,1,6,6,6,6,6,6,1,1,6,-1]
private theorem k197_12 : ClosedSkeleton12 w197_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket197 : List (List Int) := [w197_0,w197_1,w197_2,w197_3,w197_4,w197_5,w197_6,w197_7,w197_8,w197_9,w197_10,w197_11,w197_12]
private theorem cov197 : dfaShardWords suffix197 6 = bucket197 := by decide +kernel
theorem close197 (v : List Int) (hv : v ∈ dfaShardWords suffix197 6) : ClosedSkeleton12 v := by
  rw [cov197] at hv
  simp only [bucket197,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k197_0
  · exact hv.symm ▸ k197_1
  · exact hv.symm ▸ k197_2
  · exact hv.symm ▸ k197_3
  · exact hv.symm ▸ k197_4
  · exact hv.symm ▸ k197_5
  · exact hv.symm ▸ k197_6
  · exact hv.symm ▸ k197_7
  · exact hv.symm ▸ k197_8
  · exact hv.symm ▸ k197_9
  · exact hv.symm ▸ k197_10
  · exact hv.symm ▸ k197_11
  · exact hv.symm ▸ k197_12
#print axioms close197
end AK3.Cost13.Batch
