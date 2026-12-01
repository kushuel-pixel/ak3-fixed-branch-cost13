import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix94 : List Int := [-6,1,-6,-1,-6,-1]
private def w94_0 : List Int := [1,-6,-1,-1,-1,-1,-6,1,-6,-1,-6,-1]
private theorem k94_0 : ClosedSkeleton12 w94_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w94_1 : List Int := [-6,-6,-6,1,-6,-1,-6,1,-6,-1,-6,-1]
private theorem k94_1 : ClosedSkeleton12 w94_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w94_2 : List Int := [6,6,6,1,-6,-1,-6,1,-6,-1,-6,-1]
private theorem k94_2 : ClosedSkeleton12 w94_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w94_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w94_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w94_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w94_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w94_2 28 (by decide +kernel))
private def w94_3 : List Int := [1,-6,1,1,1,1,-6,1,-6,-1,-6,-1]
private theorem k94_3 : ClosedSkeleton12 w94_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w94_4 : List Int := [-6,-6,-6,1,-6,1,-6,1,-6,-1,-6,-1]
private theorem k94_4 : ClosedSkeleton12 w94_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w94_5 : List Int := [6,6,6,1,-6,1,-6,1,-6,-1,-6,-1]
private theorem k94_5 : ClosedSkeleton12 w94_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w94_6 : List Int := [-1,-1,-1,-1,-1,-6,-6,1,-6,-1,-6,-1]
private theorem k94_6 : ClosedSkeleton12 w94_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w94_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w94_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w94_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w94_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w94_6 28 (by decide +kernel))
private def w94_7 : List Int := [-6,1,1,6,-1,-6,-6,1,-6,-1,-6,-1]
private theorem k94_7 : ClosedSkeleton12 w94_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w94_8 : List Int := [6,1,6,-1,-6,-6,-6,1,-6,-1,-6,-1]
private theorem k94_8 : ClosedSkeleton12 w94_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket94 : List (List Int) := [w94_0,w94_1,w94_2,w94_3,w94_4,w94_5,w94_6,w94_7,w94_8]
private theorem cov94 : dfaShardWords suffix94 6 = bucket94 := by decide +kernel
theorem close94 (v : List Int) (hv : v ∈ dfaShardWords suffix94 6) : ClosedSkeleton12 v := by
  rw [cov94] at hv
  simp only [bucket94,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k94_0
  · exact hv.symm ▸ k94_1
  · exact hv.symm ▸ k94_2
  · exact hv.symm ▸ k94_3
  · exact hv.symm ▸ k94_4
  · exact hv.symm ▸ k94_5
  · exact hv.symm ▸ k94_6
  · exact hv.symm ▸ k94_7
  · exact hv.symm ▸ k94_8
#print axioms close94
end AK3.Cost13.Batch
