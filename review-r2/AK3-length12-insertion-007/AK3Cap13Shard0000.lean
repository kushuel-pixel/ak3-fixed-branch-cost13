import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix0 : List Int := [-1,-1,-1,-1,-1,-1]
private def w0_0 : List Int := [-6,-1,6,-1,-1,-1,-1,-1,-1,-1,-1,-1]
private theorem k0_0 : ClosedSkeleton12 w0_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w0_1 : List Int := [1,-6,-6,-6,-1,-1,-1,-1,-1,-1,-1,-1]
private theorem k0_1 : ClosedSkeleton12 w0_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w0_2 : List Int := [1,6,6,6,-1,-1,-1,-1,-1,-1,-1,-1]
private theorem k0_2 : ClosedSkeleton12 w0_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w0_3 : List Int := [6,-1,-1,-1,-6,-1,-1,-1,-1,-1,-1,-1]
private theorem k0_3 : ClosedSkeleton12 w0_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w0_4 : List Int := [6,1,1,1,-6,-1,-1,-1,-1,-1,-1,-1]
private theorem k0_4 : ClosedSkeleton12 w0_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w0_5 : List Int := [-1,-6,1,-6,-6,-1,-1,-1,-1,-1,-1,-1]
private theorem k0_5 : ClosedSkeleton12 w0_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w0_6 : List Int := [-6,-1,-1,-1,6,-1,-1,-1,-1,-1,-1,-1]
private theorem k0_6 : ClosedSkeleton12 w0_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w0_7 : List Int := [-6,1,1,1,6,-1,-1,-1,-1,-1,-1,-1]
private theorem k0_7 : ClosedSkeleton12 w0_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w0_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w0_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w0_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w0_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w0_7 28 (by decide +kernel))
private def w0_8 : List Int := [1,1,-6,1,6,-1,-1,-1,-1,-1,-1,-1]
private theorem k0_8 : ClosedSkeleton12 w0_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w0_9 : List Int := [-6,-6,-6,-6,-1,6,-1,-1,-1,-1,-1,-1]
private theorem k0_9 : ClosedSkeleton12 w0_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w0_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w0_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w0_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w0_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w0_9 28 (by decide +kernel))
def bucket0 : List (List Int) := [w0_0,w0_1,w0_2,w0_3,w0_4,w0_5,w0_6,w0_7,w0_8,w0_9]
private theorem cov0 : dfaShardWords suffix0 6 = bucket0 := by decide +kernel
theorem close0 (v : List Int) (hv : v ∈ dfaShardWords suffix0 6) : ClosedSkeleton12 v := by
  rw [cov0] at hv
  simp only [bucket0,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k0_0
  · exact hv.symm ▸ k0_1
  · exact hv.symm ▸ k0_2
  · exact hv.symm ▸ k0_3
  · exact hv.symm ▸ k0_4
  · exact hv.symm ▸ k0_5
  · exact hv.symm ▸ k0_6
  · exact hv.symm ▸ k0_7
  · exact hv.symm ▸ k0_8
  · exact hv.symm ▸ k0_9
#print axioms close0
end AK3.Cost13.Batch
