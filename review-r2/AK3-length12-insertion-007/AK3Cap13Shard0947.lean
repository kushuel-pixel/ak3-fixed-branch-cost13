import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix947 : List Int := [6,-1,-1,6,6,6]
private def w947_0 : List Int := [1,-6,-1,-1,-1,-1,6,-1,-1,6,6,6]
private theorem k947_0 : ClosedSkeleton12 w947_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w947_1 : List Int := [-6,-6,-6,1,-6,-1,6,-1,-1,6,6,6]
private theorem k947_1 : ClosedSkeleton12 w947_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w947_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w947_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w947_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w947_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w947_1 28 (by decide +kernel))
private def w947_2 : List Int := [6,6,6,1,-6,-1,6,-1,-1,6,6,6]
private theorem k947_2 : ClosedSkeleton12 w947_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w947_3 : List Int := [1,-6,1,1,1,1,6,-1,-1,6,6,6]
private theorem k947_3 : ClosedSkeleton12 w947_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w947_4 : List Int := [-6,-6,-6,1,-6,1,6,-1,-1,6,6,6]
private theorem k947_4 : ClosedSkeleton12 w947_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w947_5 : List Int := [6,6,6,1,-6,1,6,-1,-1,6,6,6]
private theorem k947_5 : ClosedSkeleton12 w947_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w947_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w947_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w947_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w947_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w947_5 28 (by decide +kernel))
private def w947_6 : List Int := [6,-1,-1,6,-1,6,6,-1,-1,6,6,6]
private theorem k947_6 : ClosedSkeleton12 w947_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w947_7 : List Int := [-6,-1,6,-1,6,6,6,-1,-1,6,6,6]
private theorem k947_7 : ClosedSkeleton12 w947_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w947_8 : List Int := [1,6,6,6,6,6,6,-1,-1,6,6,6]
private theorem k947_8 : ClosedSkeleton12 w947_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket947 : List (List Int) := [w947_0,w947_1,w947_2,w947_3,w947_4,w947_5,w947_6,w947_7,w947_8]
private theorem cov947 : dfaShardWords suffix947 6 = bucket947 := by decide +kernel
theorem close947 (v : List Int) (hv : v ∈ dfaShardWords suffix947 6) : ClosedSkeleton12 v := by
  rw [cov947] at hv
  simp only [bucket947,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k947_0
  · exact hv.symm ▸ k947_1
  · exact hv.symm ▸ k947_2
  · exact hv.symm ▸ k947_3
  · exact hv.symm ▸ k947_4
  · exact hv.symm ▸ k947_5
  · exact hv.symm ▸ k947_6
  · exact hv.symm ▸ k947_7
  · exact hv.symm ▸ k947_8
#print axioms close947
end AK3.Cost13.Batch
