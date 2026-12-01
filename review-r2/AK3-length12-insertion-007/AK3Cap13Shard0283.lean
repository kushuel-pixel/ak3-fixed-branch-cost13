import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix283 : List Int := [1,-6,1,-6,1,1]
private def w283_0 : List Int := [6,-1,-6,-6,1,1,1,-6,1,-6,1,1]
private theorem k283_0 : ClosedSkeleton12 w283_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w283_1 : List Int := [6,-1,6,6,1,1,1,-6,1,-6,1,1]
private theorem k283_1 : ClosedSkeleton12 w283_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w283_2 : List Int := [-1,6,6,1,-6,1,1,-6,1,-6,1,1]
private theorem k283_2 : ClosedSkeleton12 w283_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w283_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w283_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w283_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w283_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w283_2 28 (by decide +kernel))
private def w283_3 : List Int := [-6,-6,-6,-6,-6,1,1,-6,1,-6,1,1]
private theorem k283_3 : ClosedSkeleton12 w283_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w283_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w283_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w283_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w283_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w283_3 28 (by decide +kernel))
private def w283_4 : List Int := [-6,1,-6,-1,-1,6,1,-6,1,-6,1,1]
private theorem k283_4 : ClosedSkeleton12 w283_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w283_5 : List Int := [6,6,1,-6,1,6,1,-6,1,-6,1,1]
private theorem k283_5 : ClosedSkeleton12 w283_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w283_6 : List Int := [-1,-1,6,1,6,6,1,-6,1,-6,1,1]
private theorem k283_6 : ClosedSkeleton12 w283_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket283 : List (List Int) := [w283_0,w283_1,w283_2,w283_3,w283_4,w283_5,w283_6]
private theorem cov283 : dfaShardWords suffix283 6 = bucket283 := by decide +kernel
theorem close283 (v : List Int) (hv : v ∈ dfaShardWords suffix283 6) : ClosedSkeleton12 v := by
  rw [cov283] at hv
  simp only [bucket283,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k283_0
  · exact hv.symm ▸ k283_1
  · exact hv.symm ▸ k283_2
  · exact hv.symm ▸ k283_3
  · exact hv.symm ▸ k283_4
  · exact hv.symm ▸ k283_5
  · exact hv.symm ▸ k283_6
#print axioms close283
end AK3.Cost13.Batch
