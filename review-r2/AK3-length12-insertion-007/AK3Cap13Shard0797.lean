import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix797 : List Int := [-6,-6,1,6,-1,6]
private def w797_0 : List Int := [1,6,1,-6,-1,-1,-6,-6,1,6,-1,6]
private theorem k797_0 : ClosedSkeleton12 w797_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w797_1 : List Int := [-1,6,6,1,-6,-1,-6,-6,1,6,-1,6]
private theorem k797_1 : ClosedSkeleton12 w797_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w797_2 : List Int := [-6,-6,-6,-6,-6,-1,-6,-6,1,6,-1,6]
private theorem k797_2 : ClosedSkeleton12 w797_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w797_3 : List Int := [6,1,1,1,1,1,-6,-6,1,6,-1,6]
private theorem k797_3 : ClosedSkeleton12 w797_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w797_4 : List Int := [-1,-6,1,-6,1,1,-6,-6,1,6,-1,6]
private theorem k797_4 : ClosedSkeleton12 w797_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w797_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w797_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w797_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w797_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w797_4 28 (by decide +kernel))
private def w797_5 : List Int := [1,-6,-6,1,-6,1,-6,-6,1,6,-1,6]
private theorem k797_5 : ClosedSkeleton12 w797_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w797_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w797_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w797_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w797_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w797_5 28 (by decide +kernel))
private def w797_6 : List Int := [-1,-1,-1,6,-1,-6,-6,-6,1,6,-1,6]
private theorem k797_6 : ClosedSkeleton12 w797_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w797_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w797_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w797_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w797_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w797_6 28 (by decide +kernel))
private def w797_7 : List Int := [1,1,1,6,-1,-6,-6,-6,1,6,-1,6]
private theorem k797_7 : ClosedSkeleton12 w797_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w797_8 : List Int := [6,-1,-6,-6,-6,-6,-6,-6,1,6,-1,6]
private theorem k797_8 : ClosedSkeleton12 w797_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket797 : List (List Int) := [w797_0,w797_1,w797_2,w797_3,w797_4,w797_5,w797_6,w797_7,w797_8]
private theorem cov797 : dfaShardWords suffix797 6 = bucket797 := by decide +kernel
theorem close797 (v : List Int) (hv : v ∈ dfaShardWords suffix797 6) : ClosedSkeleton12 v := by
  rw [cov797] at hv
  simp only [bucket797,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k797_0
  · exact hv.symm ▸ k797_1
  · exact hv.symm ▸ k797_2
  · exact hv.symm ▸ k797_3
  · exact hv.symm ▸ k797_4
  · exact hv.symm ▸ k797_5
  · exact hv.symm ▸ k797_6
  · exact hv.symm ▸ k797_7
  · exact hv.symm ▸ k797_8
#print axioms close797
end AK3.Cost13.Batch
