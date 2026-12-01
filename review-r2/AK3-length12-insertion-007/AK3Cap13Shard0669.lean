import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix669 : List Int := [1,1,6,-1,-6,-6]
private def w669_0 : List Int := [6,-1,-6,-6,1,1,1,1,6,-1,-6,-6]
private theorem k669_0 : ClosedSkeleton12 w669_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w669_1 : List Int := [6,-1,6,6,1,1,1,1,6,-1,-6,-6]
private theorem k669_1 : ClosedSkeleton12 w669_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w669_2 : List Int := [-1,6,6,1,-6,1,1,1,6,-1,-6,-6]
private theorem k669_2 : ClosedSkeleton12 w669_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w669_3 : List Int := [-6,-6,-6,-6,-6,1,1,1,6,-1,-6,-6]
private theorem k669_3 : ClosedSkeleton12 w669_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w669_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w669_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w669_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w669_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w669_3 28 (by decide +kernel))
private def w669_4 : List Int := [-6,1,-6,-1,-1,6,1,1,6,-1,-6,-6]
private theorem k669_4 : ClosedSkeleton12 w669_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w669_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w669_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w669_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w669_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w669_4 28 (by decide +kernel))
private def w669_5 : List Int := [6,6,1,-6,1,6,1,1,6,-1,-6,-6]
private theorem k669_5 : ClosedSkeleton12 w669_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w669_6 : List Int := [-1,-1,6,1,6,6,1,1,6,-1,-6,-6]
private theorem k669_6 : ClosedSkeleton12 w669_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket669 : List (List Int) := [w669_0,w669_1,w669_2,w669_3,w669_4,w669_5,w669_6]
private theorem cov669 : dfaShardWords suffix669 6 = bucket669 := by decide +kernel
theorem close669 (v : List Int) (hv : v ∈ dfaShardWords suffix669 6) : ClosedSkeleton12 v := by
  rw [cov669] at hv
  simp only [bucket669,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k669_0
  · exact hv.symm ▸ k669_1
  · exact hv.symm ▸ k669_2
  · exact hv.symm ▸ k669_3
  · exact hv.symm ▸ k669_4
  · exact hv.symm ▸ k669_5
  · exact hv.symm ▸ k669_6
#print axioms close669
end AK3.Cost13.Batch
