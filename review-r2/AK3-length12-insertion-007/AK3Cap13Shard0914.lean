import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix914 : List Int := [6,1,6,-1,6,6]
private def w914_0 : List Int := [6,-1,-6,1,-6,-1,6,1,6,-1,6,6]
private theorem k914_0 : ClosedSkeleton12 w914_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w914_1 : List Int := [6,-1,6,1,-6,-1,6,1,6,-1,6,6]
private theorem k914_1 : ClosedSkeleton12 w914_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w914_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w914_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w914_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w914_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w914_1 28 (by decide +kernel))
private def w914_2 : List Int := [-1,-6,-1,-1,6,-1,6,1,6,-1,6,6]
private theorem k914_2 : ClosedSkeleton12 w914_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w914_3 : List Int := [6,1,6,-1,-6,1,6,1,6,-1,6,6]
private theorem k914_3 : ClosedSkeleton12 w914_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w914_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w914_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w914_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w914_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w914_3 28 (by decide +kernel))
private def w914_4 : List Int := [1,-6,-1,-1,6,1,6,1,6,-1,6,6]
private theorem k914_4 : ClosedSkeleton12 w914_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w914_5 : List Int := [1,-6,1,1,6,1,6,1,6,-1,6,6]
private theorem k914_5 : ClosedSkeleton12 w914_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w914_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w914_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w914_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w914_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w914_5 28 (by decide +kernel))
private def w914_6 : List Int := [-6,-1,-1,-1,-1,6,6,1,6,-1,6,6]
private theorem k914_6 : ClosedSkeleton12 w914_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w914_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w914_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w914_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w914_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w914_6 28 (by decide +kernel))
def bucket914 : List (List Int) := [w914_0,w914_1,w914_2,w914_3,w914_4,w914_5,w914_6]
private theorem cov914 : dfaShardWords suffix914 6 = bucket914 := by decide +kernel
theorem close914 (v : List Int) (hv : v ∈ dfaShardWords suffix914 6) : ClosedSkeleton12 v := by
  rw [cov914] at hv
  simp only [bucket914,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k914_0
  · exact hv.symm ▸ k914_1
  · exact hv.symm ▸ k914_2
  · exact hv.symm ▸ k914_3
  · exact hv.symm ▸ k914_4
  · exact hv.symm ▸ k914_5
  · exact hv.symm ▸ k914_6
#print axioms close914
end AK3.Cost13.Batch
