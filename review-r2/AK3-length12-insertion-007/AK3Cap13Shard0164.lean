import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix164 : List Int := [6,-1,-1,-1,6,-1]
private def w164_0 : List Int := [6,1,1,-6,-1,-1,6,-1,-1,-1,6,-1]
private theorem k164_0 : ClosedSkeleton12 w164_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w164_1 : List Int := [6,1,1,6,-1,-1,6,-1,-1,-1,6,-1]
private theorem k164_1 : ClosedSkeleton12 w164_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w164_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w164_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w164_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w164_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w164_1 28 (by decide +kernel))
private def w164_2 : List Int := [1,6,-1,-1,-6,-1,6,-1,-1,-1,6,-1]
private theorem k164_2 : ClosedSkeleton12 w164_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w164_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w164_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w164_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w164_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w164_2 28 (by decide +kernel))
private def w164_3 : List Int := [-6,1,-6,1,6,-1,6,-1,-1,-1,6,-1]
private theorem k164_3 : ClosedSkeleton12 w164_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w164_4 : List Int := [-6,-6,-1,-6,-6,1,6,-1,-1,-1,6,-1]
private theorem k164_4 : ClosedSkeleton12 w164_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w164_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w164_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w164_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w164_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w164_4 28 (by decide +kernel))
private def w164_5 : List Int := [-6,-6,-1,6,6,1,6,-1,-1,-1,6,-1]
private theorem k164_5 : ClosedSkeleton12 w164_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w164_6 : List Int := [1,-6,-1,6,-1,6,6,-1,-1,-1,6,-1]
private theorem k164_6 : ClosedSkeleton12 w164_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w164_7 : List Int := [1,-6,1,6,-1,6,6,-1,-1,-1,6,-1]
private theorem k164_7 : ClosedSkeleton12 w164_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w164_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w164_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w164_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w164_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w164_7 28 (by decide +kernel))
private def w164_8 : List Int := [-6,-1,-6,-6,1,6,6,-1,-1,-1,6,-1]
private theorem k164_8 : ClosedSkeleton12 w164_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w164_9 : List Int := [-1,6,6,1,6,6,6,-1,-1,-1,6,-1]
private theorem k164_9 : ClosedSkeleton12 w164_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket164 : List (List Int) := [w164_0,w164_1,w164_2,w164_3,w164_4,w164_5,w164_6,w164_7,w164_8,w164_9]
private theorem cov164 : dfaShardWords suffix164 6 = bucket164 := by decide +kernel
theorem close164 (v : List Int) (hv : v ∈ dfaShardWords suffix164 6) : ClosedSkeleton12 v := by
  rw [cov164] at hv
  simp only [bucket164,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k164_0
  · exact hv.symm ▸ k164_1
  · exact hv.symm ▸ k164_2
  · exact hv.symm ▸ k164_3
  · exact hv.symm ▸ k164_4
  · exact hv.symm ▸ k164_5
  · exact hv.symm ▸ k164_6
  · exact hv.symm ▸ k164_7
  · exact hv.symm ▸ k164_8
  · exact hv.symm ▸ k164_9
#print axioms close164
end AK3.Cost13.Batch
