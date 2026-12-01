import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix8 : List Int := [6,6,-1,-1,-1,-1]
private def w8_0 : List Int := [-6,-6,-1,-6,-1,-1,6,6,-1,-1,-1,-1]
private theorem k8_0 : ClosedSkeleton12 w8_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w8_1 : List Int := [-6,-6,-1,6,-1,-1,6,6,-1,-1,-1,-1]
private theorem k8_1 : ClosedSkeleton12 w8_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w8_2 : List Int := [-1,-1,6,1,-6,-1,6,6,-1,-1,-1,-1]
private theorem k8_2 : ClosedSkeleton12 w8_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w8_3 : List Int := [6,1,-6,-6,-6,-1,6,6,-1,-1,-1,-1]
private theorem k8_3 : ClosedSkeleton12 w8_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w8_4 : List Int := [1,6,1,6,6,-1,6,6,-1,-1,-1,-1]
private theorem k8_4 : ClosedSkeleton12 w8_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w8_5 : List Int := [6,1,6,6,6,-1,6,6,-1,-1,-1,-1]
private theorem k8_5 : ClosedSkeleton12 w8_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w8_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w8_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w8_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w8_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w8_5 28 (by decide +kernel))
private def w8_6 : List Int := [6,-1,-6,-6,-6,1,6,6,-1,-1,-1,-1]
private theorem k8_6 : ClosedSkeleton12 w8_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w8_7 : List Int := [6,-1,6,6,6,1,6,6,-1,-1,-1,-1]
private theorem k8_7 : ClosedSkeleton12 w8_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w8_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w8_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w8_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w8_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w8_7 28 (by decide +kernel))
private def w8_8 : List Int := [-6,1,1,6,1,6,6,6,-1,-1,-1,-1]
private theorem k8_8 : ClosedSkeleton12 w8_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w8_9 : List Int := [-1,-6,-1,-1,6,6,6,6,-1,-1,-1,-1]
private theorem k8_9 : ClosedSkeleton12 w8_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket8 : List (List Int) := [w8_0,w8_1,w8_2,w8_3,w8_4,w8_5,w8_6,w8_7,w8_8,w8_9]
private theorem cov8 : dfaShardWords suffix8 6 = bucket8 := by decide +kernel
theorem close8 (v : List Int) (hv : v ∈ dfaShardWords suffix8 6) : ClosedSkeleton12 v := by
  rw [cov8] at hv
  simp only [bucket8,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k8_0
  · exact hv.symm ▸ k8_1
  · exact hv.symm ▸ k8_2
  · exact hv.symm ▸ k8_3
  · exact hv.symm ▸ k8_4
  · exact hv.symm ▸ k8_5
  · exact hv.symm ▸ k8_6
  · exact hv.symm ▸ k8_7
  · exact hv.symm ▸ k8_8
  · exact hv.symm ▸ k8_9
#print axioms close8
end AK3.Cost13.Batch
