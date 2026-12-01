import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix148 : List Int := [1,-6,1,-6,-6,-1]
private def w148_0 : List Int := [-6,1,1,6,1,1,1,-6,1,-6,-6,-1]
private theorem k148_0 : ClosedSkeleton12 w148_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w148_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w148_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w148_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w148_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w148_0 28 (by decide +kernel))
private def w148_1 : List Int := [6,-1,-6,1,-6,1,1,-6,1,-6,-6,-1]
private theorem k148_1 : ClosedSkeleton12 w148_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w148_2 : List Int := [6,-1,6,1,-6,1,1,-6,1,-6,-6,-1]
private theorem k148_2 : ClosedSkeleton12 w148_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w148_3 : List Int := [-1,-6,-1,-1,6,1,1,-6,1,-6,-6,-1]
private theorem k148_3 : ClosedSkeleton12 w148_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w148_4 : List Int := [6,1,-6,-6,-1,-6,1,-6,1,-6,-6,-1]
private theorem k148_4 : ClosedSkeleton12 w148_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w148_5 : List Int := [-1,6,-1,6,1,-6,1,-6,1,-6,-6,-1]
private theorem k148_5 : ClosedSkeleton12 w148_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w148_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w148_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w148_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w148_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w148_5 28 (by decide +kernel))
private def w148_6 : List Int := [1,6,6,-1,-6,-6,1,-6,1,-6,-6,-1]
private theorem k148_6 : ClosedSkeleton12 w148_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w148_7 : List Int := [1,6,6,1,-6,-6,1,-6,1,-6,-6,-1]
private theorem k148_7 : ClosedSkeleton12 w148_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w148_8 : List Int := [-1,-1,-6,-1,-1,6,1,-6,1,-6,-6,-1]
private theorem k148_8 : ClosedSkeleton12 w148_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w148_9 : List Int := [-1,-1,-6,1,1,6,1,-6,1,-6,-6,-1]
private theorem k148_9 : ClosedSkeleton12 w148_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket148 : List (List Int) := [w148_0,w148_1,w148_2,w148_3,w148_4,w148_5,w148_6,w148_7,w148_8,w148_9]
private theorem cov148 : dfaShardWords suffix148 6 = bucket148 := by decide +kernel
theorem close148 (v : List Int) (hv : v ∈ dfaShardWords suffix148 6) : ClosedSkeleton12 v := by
  rw [cov148] at hv
  simp only [bucket148,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k148_0
  · exact hv.symm ▸ k148_1
  · exact hv.symm ▸ k148_2
  · exact hv.symm ▸ k148_3
  · exact hv.symm ▸ k148_4
  · exact hv.symm ▸ k148_5
  · exact hv.symm ▸ k148_6
  · exact hv.symm ▸ k148_7
  · exact hv.symm ▸ k148_8
  · exact hv.symm ▸ k148_9
#print axioms close148
end AK3.Cost13.Batch
