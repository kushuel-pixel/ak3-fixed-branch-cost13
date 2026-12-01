import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix919 : List Int := [-6,1,1,1,6,6]
private def w919_0 : List Int := [1,1,-6,-1,-1,-1,-6,1,1,1,6,6]
private theorem k919_0 : ClosedSkeleton12 w919_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w919_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w919_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w919_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w919_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w919_0 28 (by decide +kernel))
private def w919_1 : List Int := [6,6,6,6,6,-1,-6,1,1,1,6,6]
private theorem k919_1 : ClosedSkeleton12 w919_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w919_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w919_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w919_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w919_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w919_1 28 (by decide +kernel))
private def w919_2 : List Int := [-6,1,1,1,1,1,-6,1,1,1,6,6]
private theorem k919_2 : ClosedSkeleton12 w919_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w919_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w919_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w919_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w919_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w919_2 28 (by decide +kernel))
private def w919_3 : List Int := [1,1,-6,1,1,1,-6,1,1,1,6,6]
private theorem k919_3 : ClosedSkeleton12 w919_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w919_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w919_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w919_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w919_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w919_3 28 (by decide +kernel))
private def w919_4 : List Int := [1,-6,-6,-6,1,-6,-6,1,1,1,6,6]
private theorem k919_4 : ClosedSkeleton12 w919_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w919_5 : List Int := [1,6,6,6,1,-6,-6,1,1,1,6,6]
private theorem k919_5 : ClosedSkeleton12 w919_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w919_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w919_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w919_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w919_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w919_5 28 (by decide +kernel))
def bucket919 : List (List Int) := [w919_0,w919_1,w919_2,w919_3,w919_4,w919_5]
private theorem cov919 : dfaShardWords suffix919 6 = bucket919 := by decide +kernel
theorem close919 (v : List Int) (hv : v ∈ dfaShardWords suffix919 6) : ClosedSkeleton12 v := by
  rw [cov919] at hv
  simp only [bucket919,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k919_0
  · exact hv.symm ▸ k919_1
  · exact hv.symm ▸ k919_2
  · exact hv.symm ▸ k919_3
  · exact hv.symm ▸ k919_4
  · exact hv.symm ▸ k919_5
#print axioms close919
end AK3.Cost13.Batch
