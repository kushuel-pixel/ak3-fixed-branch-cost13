import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix288 : List Int := [-1,-1,-6,-6,1,1]
private def w288_0 : List Int := [6,-1,-1,-1,6,-1,-1,-1,-6,-6,1,1]
private theorem k288_0 : ClosedSkeleton12 w288_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w288_1 : List Int := [6,1,1,1,6,-1,-1,-1,-6,-6,1,1]
private theorem k288_1 : ClosedSkeleton12 w288_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w288_2 : List Int := [1,1,1,1,1,-6,-1,-1,-6,-6,1,1]
private theorem k288_2 : ClosedSkeleton12 w288_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w288_3 : List Int := [6,6,-1,-6,-6,-6,-1,-1,-6,-6,1,1]
private theorem k288_3 : ClosedSkeleton12 w288_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w288_4 : List Int := [6,6,-1,6,6,6,-1,-1,-6,-6,1,1]
private theorem k288_4 : ClosedSkeleton12 w288_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w288_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w288_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w288_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w288_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w288_4 28 (by decide +kernel))
private def w288_5 : List Int := [-1,6,6,6,6,6,-1,-1,-6,-6,1,1]
private theorem k288_5 : ClosedSkeleton12 w288_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w288_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w288_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w288_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w288_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w288_5 28 (by decide +kernel))
def bucket288 : List (List Int) := [w288_0,w288_1,w288_2,w288_3,w288_4,w288_5]
private theorem cov288 : dfaShardWords suffix288 6 = bucket288 := by decide +kernel
theorem close288 (v : List Int) (hv : v ∈ dfaShardWords suffix288 6) : ClosedSkeleton12 v := by
  rw [cov288] at hv
  simp only [bucket288,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k288_0
  · exact hv.symm ▸ k288_1
  · exact hv.symm ▸ k288_2
  · exact hv.symm ▸ k288_3
  · exact hv.symm ▸ k288_4
  · exact hv.symm ▸ k288_5
#print axioms close288
end AK3.Cost13.Batch
