import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix137 : List Int := [6,-1,-1,-6,-6,-1]
private def w137_0 : List Int := [1,1,6,-1,-1,-1,6,-1,-1,-6,-6,-1]
private theorem k137_0 : ClosedSkeleton12 w137_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w137_1 : List Int := [1,6,-1,-6,-1,-1,6,-1,-1,-6,-6,-1]
private theorem k137_1 : ClosedSkeleton12 w137_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w137_2 : List Int := [-1,-6,-6,1,-6,-1,6,-1,-1,-6,-6,-1]
private theorem k137_2 : ClosedSkeleton12 w137_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w137_3 : List Int := [-1,-6,-6,1,6,-1,6,-1,-1,-6,-6,-1]
private theorem k137_3 : ClosedSkeleton12 w137_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w137_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w137_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w137_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w137_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w137_3 28 (by decide +kernel))
private def w137_4 : List Int := [1,1,6,1,1,1,6,-1,-1,-6,-6,-1]
private theorem k137_4 : ClosedSkeleton12 w137_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w137_5 : List Int := [-1,6,1,-6,1,1,6,-1,-1,-6,-6,-1]
private theorem k137_5 : ClosedSkeleton12 w137_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w137_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w137_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w137_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w137_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w137_5 28 (by decide +kernel))
private def w137_6 : List Int := [-1,6,1,6,1,1,6,-1,-1,-6,-6,-1]
private theorem k137_6 : ClosedSkeleton12 w137_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w137_7 : List Int := [1,-6,-6,-1,-6,1,6,-1,-1,-6,-6,-1]
private theorem k137_7 : ClosedSkeleton12 w137_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w137_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w137_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w137_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w137_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w137_7 28 (by decide +kernel))
private def w137_8 : List Int := [1,-6,-6,-6,1,6,6,-1,-1,-6,-6,-1]
private theorem k137_8 : ClosedSkeleton12 w137_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w137_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w137_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w137_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w137_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w137_8 28 (by decide +kernel))
private def w137_9 : List Int := [1,6,6,6,1,6,6,-1,-1,-6,-6,-1]
private theorem k137_9 : ClosedSkeleton12 w137_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w137_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w137_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w137_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w137_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w137_9 28 (by decide +kernel))
def bucket137 : List (List Int) := [w137_0,w137_1,w137_2,w137_3,w137_4,w137_5,w137_6,w137_7,w137_8,w137_9]
private theorem cov137 : dfaShardWords suffix137 6 = bucket137 := by decide +kernel
theorem close137 (v : List Int) (hv : v ∈ dfaShardWords suffix137 6) : ClosedSkeleton12 v := by
  rw [cov137] at hv
  simp only [bucket137,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k137_0
  · exact hv.symm ▸ k137_1
  · exact hv.symm ▸ k137_2
  · exact hv.symm ▸ k137_3
  · exact hv.symm ▸ k137_4
  · exact hv.symm ▸ k137_5
  · exact hv.symm ▸ k137_6
  · exact hv.symm ▸ k137_7
  · exact hv.symm ▸ k137_8
  · exact hv.symm ▸ k137_9
#print axioms close137
end AK3.Cost13.Batch
