import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix214 : List Int := [1,6,6,1,6,-1]
private def w214_0 : List Int := [-6,-1,-6,-6,1,1,1,6,6,1,6,-1]
private theorem k214_0 : ClosedSkeleton12 w214_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w214_1 : List Int := [-1,6,6,1,6,1,1,6,6,1,6,-1]
private theorem k214_1 : ClosedSkeleton12 w214_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w214_2 : List Int := [1,6,-1,-1,-1,-6,1,6,6,1,6,-1]
private theorem k214_2 : ClosedSkeleton12 w214_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w214_3 : List Int := [-6,-6,1,6,-1,-6,1,6,6,1,6,-1]
private theorem k214_3 : ClosedSkeleton12 w214_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w214_4 : List Int := [1,6,1,1,1,-6,1,6,6,1,6,-1]
private theorem k214_4 : ClosedSkeleton12 w214_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w214_5 : List Int := [6,1,6,1,1,-6,1,6,6,1,6,-1]
private theorem k214_5 : ClosedSkeleton12 w214_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w214_6 : List Int := [-1,-1,-6,-1,-6,-6,1,6,6,1,6,-1]
private theorem k214_6 : ClosedSkeleton12 w214_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w214_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w214_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w214_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w214_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w214_6 28 (by decide +kernel))
private def w214_7 : List Int := [-1,-1,-6,1,-6,-6,1,6,6,1,6,-1]
private theorem k214_7 : ClosedSkeleton12 w214_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w214_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w214_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w214_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w214_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w214_7 28 (by decide +kernel))
private def w214_8 : List Int := [1,-6,-1,-1,-1,6,1,6,6,1,6,-1]
private theorem k214_8 : ClosedSkeleton12 w214_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w214_9 : List Int := [1,-6,1,1,1,6,1,6,6,1,6,-1]
private theorem k214_9 : ClosedSkeleton12 w214_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket214 : List (List Int) := [w214_0,w214_1,w214_2,w214_3,w214_4,w214_5,w214_6,w214_7,w214_8,w214_9]
private theorem cov214 : dfaShardWords suffix214 6 = bucket214 := by decide +kernel
theorem close214 (v : List Int) (hv : v ∈ dfaShardWords suffix214 6) : ClosedSkeleton12 v := by
  rw [cov214] at hv
  simp only [bucket214,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k214_0
  · exact hv.symm ▸ k214_1
  · exact hv.symm ▸ k214_2
  · exact hv.symm ▸ k214_3
  · exact hv.symm ▸ k214_4
  · exact hv.symm ▸ k214_5
  · exact hv.symm ▸ k214_6
  · exact hv.symm ▸ k214_7
  · exact hv.symm ▸ k214_8
  · exact hv.symm ▸ k214_9
#print axioms close214
end AK3.Cost13.Batch
