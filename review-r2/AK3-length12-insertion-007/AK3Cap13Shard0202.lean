import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix202 : List Int := [-6,1,-6,1,6,-1]
private def w202_0 : List Int := [-6,-6,1,6,1,1,-6,1,-6,1,6,-1]
private theorem k202_0 : ClosedSkeleton12 w202_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w202_1 : List Int := [-1,6,-1,-6,-6,1,-6,1,-6,1,6,-1]
private theorem k202_1 : ClosedSkeleton12 w202_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w202_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w202_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w202_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w202_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w202_1 28 (by decide +kernel))
private def w202_2 : List Int := [1,1,6,-1,6,1,-6,1,-6,1,6,-1]
private theorem k202_2 : ClosedSkeleton12 w202_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w202_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w202_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w202_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w202_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w202_2 28 (by decide +kernel))
private def w202_3 : List Int := [1,6,6,-1,-1,-6,-6,1,-6,1,6,-1]
private theorem k202_3 : ClosedSkeleton12 w202_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w202_4 : List Int := [-1,-1,6,6,-1,-6,-6,1,-6,1,6,-1]
private theorem k202_4 : ClosedSkeleton12 w202_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w202_5 : List Int := [1,6,6,1,1,-6,-6,1,-6,1,6,-1]
private theorem k202_5 : ClosedSkeleton12 w202_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w202_6 : List Int := [-1,-1,6,6,1,-6,-6,1,-6,1,6,-1]
private theorem k202_6 : ClosedSkeleton12 w202_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w202_7 : List Int := [-6,-1,6,-1,-6,-6,-6,1,-6,1,6,-1]
private theorem k202_7 : ClosedSkeleton12 w202_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w202_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w202_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w202_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w202_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w202_7 28 (by decide +kernel))
private def w202_8 : List Int := [1,-6,-6,-6,-6,-6,-6,1,-6,1,6,-1]
private theorem k202_8 : ClosedSkeleton12 w202_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket202 : List (List Int) := [w202_0,w202_1,w202_2,w202_3,w202_4,w202_5,w202_6,w202_7,w202_8]
private theorem cov202 : dfaShardWords suffix202 6 = bucket202 := by decide +kernel
theorem close202 (v : List Int) (hv : v ∈ dfaShardWords suffix202 6) : ClosedSkeleton12 v := by
  rw [cov202] at hv
  simp only [bucket202,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k202_0
  · exact hv.symm ▸ k202_1
  · exact hv.symm ▸ k202_2
  · exact hv.symm ▸ k202_3
  · exact hv.symm ▸ k202_4
  · exact hv.symm ▸ k202_5
  · exact hv.symm ▸ k202_6
  · exact hv.symm ▸ k202_7
  · exact hv.symm ▸ k202_8
#print axioms close202
end AK3.Cost13.Batch
