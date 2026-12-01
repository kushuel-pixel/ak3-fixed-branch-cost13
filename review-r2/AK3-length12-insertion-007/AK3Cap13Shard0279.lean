import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix279 : List Int := [1,1,1,-6,1,1]
private def w279_0 : List Int := [-6,-6,-1,-6,-6,1,1,1,1,-6,1,1]
private theorem k279_0 : ClosedSkeleton12 w279_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w279_1 : List Int := [-6,-6,-1,6,6,1,1,1,1,-6,1,1]
private theorem k279_1 : ClosedSkeleton12 w279_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w279_2 : List Int := [1,1,-6,-1,-1,-6,1,1,1,-6,1,1]
private theorem k279_2 : ClosedSkeleton12 w279_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w279_3 : List Int := [1,-6,-1,6,-1,6,1,1,1,-6,1,1]
private theorem k279_3 : ClosedSkeleton12 w279_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w279_4 : List Int := [1,-6,1,6,-1,6,1,1,1,-6,1,1]
private theorem k279_4 : ClosedSkeleton12 w279_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w279_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w279_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w279_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w279_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w279_4 28 (by decide +kernel))
private def w279_5 : List Int := [-6,-1,-6,-6,1,6,1,1,1,-6,1,1]
private theorem k279_5 : ClosedSkeleton12 w279_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w279_6 : List Int := [-1,6,6,1,6,6,1,1,1,-6,1,1]
private theorem k279_6 : ClosedSkeleton12 w279_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket279 : List (List Int) := [w279_0,w279_1,w279_2,w279_3,w279_4,w279_5,w279_6]
private theorem cov279 : dfaShardWords suffix279 6 = bucket279 := by decide +kernel
theorem close279 (v : List Int) (hv : v ∈ dfaShardWords suffix279 6) : ClosedSkeleton12 v := by
  rw [cov279] at hv
  simp only [bucket279,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k279_0
  · exact hv.symm ▸ k279_1
  · exact hv.symm ▸ k279_2
  · exact hv.symm ▸ k279_3
  · exact hv.symm ▸ k279_4
  · exact hv.symm ▸ k279_5
  · exact hv.symm ▸ k279_6
#print axioms close279
end AK3.Cost13.Batch
