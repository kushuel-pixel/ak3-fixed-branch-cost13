import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix404 : List Int := [-6,-6,-6,-6,-6,1]
private def w404_0 : List Int := [-1,-1,-6,-1,-1,-1,-6,-6,-6,-6,-6,1]
private theorem k404_0 : ClosedSkeleton12 w404_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w404_1 : List Int := [1,1,1,1,-6,-1,-6,-6,-6,-6,-6,1]
private theorem k404_1 : ClosedSkeleton12 w404_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w404_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w404_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w404_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w404_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w404_1 28 (by decide +kernel))
private def w404_2 : List Int := [-1,-1,-6,1,1,1,-6,-6,-6,-6,-6,1]
private theorem k404_2 : ClosedSkeleton12 w404_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w404_3 : List Int := [1,1,1,1,-6,1,-6,-6,-6,-6,-6,1]
private theorem k404_3 : ClosedSkeleton12 w404_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w404_4 : List Int := [-1,-6,-6,-6,-1,-6,-6,-6,-6,-6,-6,1]
private theorem k404_4 : ClosedSkeleton12 w404_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w404_5 : List Int := [6,6,-1,6,-1,-6,-6,-6,-6,-6,-6,1]
private theorem k404_5 : ClosedSkeleton12 w404_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w404_6 : List Int := [-1,6,6,6,-1,-6,-6,-6,-6,-6,-6,1]
private theorem k404_6 : ClosedSkeleton12 w404_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w404_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w404_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w404_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w404_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w404_6 28 (by decide +kernel))
private def w404_7 : List Int := [-6,-1,6,1,1,-6,-6,-6,-6,-6,-6,1]
private theorem k404_7 : ClosedSkeleton12 w404_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w404_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w404_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w404_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w404_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w404_7 28 (by decide +kernel))
private def w404_8 : List Int := [1,-6,-1,-6,-6,-6,-6,-6,-6,-6,-6,1]
private theorem k404_8 : ClosedSkeleton12 w404_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w404_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w404_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w404_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w404_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w404_8 28 (by decide +kernel))
private def w404_9 : List Int := [1,-6,1,-6,-6,-6,-6,-6,-6,-6,-6,1]
private theorem k404_9 : ClosedSkeleton12 w404_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket404 : List (List Int) := [w404_0,w404_1,w404_2,w404_3,w404_4,w404_5,w404_6,w404_7,w404_8,w404_9]
private theorem cov404 : dfaShardWords suffix404 6 = bucket404 := by decide +kernel
theorem close404 (v : List Int) (hv : v ∈ dfaShardWords suffix404 6) : ClosedSkeleton12 v := by
  rw [cov404] at hv
  simp only [bucket404,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k404_0
  · exact hv.symm ▸ k404_1
  · exact hv.symm ▸ k404_2
  · exact hv.symm ▸ k404_3
  · exact hv.symm ▸ k404_4
  · exact hv.symm ▸ k404_5
  · exact hv.symm ▸ k404_6
  · exact hv.symm ▸ k404_7
  · exact hv.symm ▸ k404_8
  · exact hv.symm ▸ k404_9
#print axioms close404
end AK3.Cost13.Batch
