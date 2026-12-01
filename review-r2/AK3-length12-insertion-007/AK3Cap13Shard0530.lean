import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix530 : List Int := [6,6,1,-6,-1,-6]
private def w530_0 : List Int := [1,1,-6,-1,-1,-1,6,6,1,-6,-1,-6]
private theorem k530_0 : ClosedSkeleton12 w530_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w530_1 : List Int := [6,6,6,6,6,-1,6,6,1,-6,-1,-6]
private theorem k530_1 : ClosedSkeleton12 w530_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w530_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w530_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w530_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w530_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w530_1 28 (by decide +kernel))
private def w530_2 : List Int := [-6,1,1,1,1,1,6,6,1,-6,-1,-6]
private theorem k530_2 : ClosedSkeleton12 w530_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w530_3 : List Int := [1,1,-6,1,1,1,6,6,1,-6,-1,-6]
private theorem k530_3 : ClosedSkeleton12 w530_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w530_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w530_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w530_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w530_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w530_3 28 (by decide +kernel))
private def w530_4 : List Int := [-1,6,-1,-1,-1,6,6,6,1,-6,-1,-6]
private theorem k530_4 : ClosedSkeleton12 w530_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w530_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w530_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w530_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w530_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w530_4 28 (by decide +kernel))
private def w530_5 : List Int := [-1,6,1,1,1,6,6,6,1,-6,-1,-6]
private theorem k530_5 : ClosedSkeleton12 w530_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w530_6 : List Int := [-6,-6,-6,-1,6,6,6,6,1,-6,-1,-6]
private theorem k530_6 : ClosedSkeleton12 w530_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w530_7 : List Int := [6,6,6,-1,6,6,6,6,1,-6,-1,-6]
private theorem k530_7 : ClosedSkeleton12 w530_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket530 : List (List Int) := [w530_0,w530_1,w530_2,w530_3,w530_4,w530_5,w530_6,w530_7]
private theorem cov530 : dfaShardWords suffix530 6 = bucket530 := by decide +kernel
theorem close530 (v : List Int) (hv : v ∈ dfaShardWords suffix530 6) : ClosedSkeleton12 v := by
  rw [cov530] at hv
  simp only [bucket530,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k530_0
  · exact hv.symm ▸ k530_1
  · exact hv.symm ▸ k530_2
  · exact hv.symm ▸ k530_3
  · exact hv.symm ▸ k530_4
  · exact hv.symm ▸ k530_5
  · exact hv.symm ▸ k530_6
  · exact hv.symm ▸ k530_7
#print axioms close530
end AK3.Cost13.Batch
