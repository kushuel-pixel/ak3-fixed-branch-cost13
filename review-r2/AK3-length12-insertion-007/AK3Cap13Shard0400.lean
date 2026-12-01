import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix400 : List Int := [-6,1,-6,-6,-6,1]
private def w400_0 : List Int := [6,1,1,-6,-1,-1,-6,1,-6,-6,-6,1]
private theorem k400_0 : ClosedSkeleton12 w400_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w400_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w400_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w400_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w400_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w400_0 28 (by decide +kernel))
private def w400_1 : List Int := [6,1,1,6,-1,-1,-6,1,-6,-6,-6,1]
private theorem k400_1 : ClosedSkeleton12 w400_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w400_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w400_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w400_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w400_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w400_1 28 (by decide +kernel))
private def w400_2 : List Int := [1,6,-1,-1,-6,-1,-6,1,-6,-6,-6,1]
private theorem k400_2 : ClosedSkeleton12 w400_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w400_3 : List Int := [-6,1,-6,1,6,-1,-6,1,-6,-6,-6,1]
private theorem k400_3 : ClosedSkeleton12 w400_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w400_4 : List Int := [-6,-6,-1,-6,-6,1,-6,1,-6,-6,-6,1]
private theorem k400_4 : ClosedSkeleton12 w400_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w400_5 : List Int := [-6,-6,-1,6,6,1,-6,1,-6,-6,-6,1]
private theorem k400_5 : ClosedSkeleton12 w400_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w400_6 : List Int := [1,1,-6,-1,-1,-6,-6,1,-6,-6,-6,1]
private theorem k400_6 : ClosedSkeleton12 w400_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket400 : List (List Int) := [w400_0,w400_1,w400_2,w400_3,w400_4,w400_5,w400_6]
private theorem cov400 : dfaShardWords suffix400 6 = bucket400 := by decide +kernel
theorem close400 (v : List Int) (hv : v ∈ dfaShardWords suffix400 6) : ClosedSkeleton12 v := by
  rw [cov400] at hv
  simp only [bucket400,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k400_0
  · exact hv.symm ▸ k400_1
  · exact hv.symm ▸ k400_2
  · exact hv.symm ▸ k400_3
  · exact hv.symm ▸ k400_4
  · exact hv.symm ▸ k400_5
  · exact hv.symm ▸ k400_6
#print axioms close400
end AK3.Cost13.Batch
