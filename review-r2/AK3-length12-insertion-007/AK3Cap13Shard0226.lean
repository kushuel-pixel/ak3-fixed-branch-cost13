import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix226 : List Int := [-6,1,1,6,6,-1]
private def w226_0 : List Int := [1,-6,-1,-6,-1,-1,-6,1,1,6,6,-1]
private theorem k226_0 : ClosedSkeleton12 w226_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w226_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w226_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w226_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w226_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w226_0 28 (by decide +kernel))
private def w226_1 : List Int := [1,-6,1,-6,-1,-1,-6,1,1,6,6,-1]
private theorem k226_1 : ClosedSkeleton12 w226_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w226_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w226_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w226_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w226_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w226_1 28 (by decide +kernel))
private def w226_2 : List Int := [-1,-6,-6,-1,6,-1,-6,1,1,6,6,-1]
private theorem k226_2 : ClosedSkeleton12 w226_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w226_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w226_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w226_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w226_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w226_2 28 (by decide +kernel))
private def w226_3 : List Int := [-1,6,-1,6,1,1,-6,1,1,6,6,-1]
private theorem k226_3 : ClosedSkeleton12 w226_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w226_4 : List Int := [1,6,6,-1,-6,1,-6,1,1,6,6,-1]
private theorem k226_4 : ClosedSkeleton12 w226_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w226_5 : List Int := [1,6,6,1,-6,1,-6,1,1,6,6,-1]
private theorem k226_5 : ClosedSkeleton12 w226_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w226_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w226_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w226_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w226_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w226_5 28 (by decide +kernel))
private def w226_6 : List Int := [1,1,1,1,6,1,-6,1,1,6,6,-1]
private theorem k226_6 : ClosedSkeleton12 w226_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w226_7 : List Int := [-6,1,-6,-1,-1,-6,-6,1,1,6,6,-1]
private theorem k226_7 : ClosedSkeleton12 w226_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w226_8 : List Int := [6,6,1,-6,1,-6,-6,1,1,6,6,-1]
private theorem k226_8 : ClosedSkeleton12 w226_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w226_9 : List Int := [1,6,1,-6,-6,-6,-6,1,1,6,6,-1]
private theorem k226_9 : ClosedSkeleton12 w226_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket226 : List (List Int) := [w226_0,w226_1,w226_2,w226_3,w226_4,w226_5,w226_6,w226_7,w226_8,w226_9]
private theorem cov226 : dfaShardWords suffix226 6 = bucket226 := by decide +kernel
theorem close226 (v : List Int) (hv : v ∈ dfaShardWords suffix226 6) : ClosedSkeleton12 v := by
  rw [cov226] at hv
  simp only [bucket226,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k226_0
  · exact hv.symm ▸ k226_1
  · exact hv.symm ▸ k226_2
  · exact hv.symm ▸ k226_3
  · exact hv.symm ▸ k226_4
  · exact hv.symm ▸ k226_5
  · exact hv.symm ▸ k226_6
  · exact hv.symm ▸ k226_7
  · exact hv.symm ▸ k226_8
  · exact hv.symm ▸ k226_9
#print axioms close226
end AK3.Cost13.Batch
