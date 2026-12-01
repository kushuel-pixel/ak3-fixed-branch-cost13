import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix295 : List Int := [1,-6,-6,-6,1,1]
private def w295_0 : List Int := [6,1,6,-1,-6,1,1,-6,-6,-6,1,1]
private theorem k295_0 : ClosedSkeleton12 w295_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w295_1 : List Int := [1,-6,-1,-1,6,1,1,-6,-6,-6,1,1]
private theorem k295_1 : ClosedSkeleton12 w295_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w295_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w295_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w295_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w295_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w295_1 28 (by decide +kernel))
private def w295_2 : List Int := [1,-6,1,1,6,1,1,-6,-6,-6,1,1]
private theorem k295_2 : ClosedSkeleton12 w295_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w295_3 : List Int := [-1,6,1,-6,-1,-6,1,-6,-6,-6,1,1]
private theorem k295_3 : ClosedSkeleton12 w295_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w295_4 : List Int := [-1,6,1,6,-1,-6,1,-6,-6,-6,1,1]
private theorem k295_4 : ClosedSkeleton12 w295_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w295_5 : List Int := [1,6,-1,-6,1,-6,1,-6,-6,-6,1,1]
private theorem k295_5 : ClosedSkeleton12 w295_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w295_6 : List Int := [6,6,1,1,-6,-6,1,-6,-6,-6,1,1]
private theorem k295_6 : ClosedSkeleton12 w295_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w295_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w295_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w295_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w295_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w295_6 28 (by decide +kernel))
private def w295_7 : List Int := [-6,-1,-1,-1,-1,6,1,-6,-6,-6,1,1]
private theorem k295_7 : ClosedSkeleton12 w295_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w295_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w295_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w295_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w295_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w295_7 28 (by decide +kernel))
def bucket295 : List (List Int) := [w295_0,w295_1,w295_2,w295_3,w295_4,w295_5,w295_6,w295_7]
private theorem cov295 : dfaShardWords suffix295 6 = bucket295 := by decide +kernel
theorem close295 (v : List Int) (hv : v ∈ dfaShardWords suffix295 6) : ClosedSkeleton12 v := by
  rw [cov295] at hv
  simp only [bucket295,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k295_0
  · exact hv.symm ▸ k295_1
  · exact hv.symm ▸ k295_2
  · exact hv.symm ▸ k295_3
  · exact hv.symm ▸ k295_4
  · exact hv.symm ▸ k295_5
  · exact hv.symm ▸ k295_6
  · exact hv.symm ▸ k295_7
#print axioms close295
end AK3.Cost13.Batch
