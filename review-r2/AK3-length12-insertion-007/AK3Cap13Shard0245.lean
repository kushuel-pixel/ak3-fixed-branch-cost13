import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix245 : List Int := [6,1,1,1,1,1]
private def w245_0 : List Int := [-1,-1,-1,-1,-6,1,6,1,1,1,1,1]
private theorem k245_0 : ClosedSkeleton12 w245_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w245_1 : List Int := [6,-1,-6,-1,-1,6,6,1,1,1,1,1]
private theorem k245_1 : ClosedSkeleton12 w245_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w245_2 : List Int := [6,-1,6,-1,-1,6,6,1,1,1,1,1]
private theorem k245_2 : ClosedSkeleton12 w245_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w245_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w245_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w245_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w245_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w245_2 28 (by decide +kernel))
private def w245_3 : List Int := [-6,-6,-1,-6,1,6,6,1,1,1,1,1]
private theorem k245_3 : ClosedSkeleton12 w245_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w245_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w245_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w245_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w245_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w245_3 28 (by decide +kernel))
private def w245_4 : List Int := [-6,-6,-1,6,1,6,6,1,1,1,1,1]
private theorem k245_4 : ClosedSkeleton12 w245_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w245_5 : List Int := [-1,-6,1,6,6,6,6,1,1,1,1,1]
private theorem k245_5 : ClosedSkeleton12 w245_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket245 : List (List Int) := [w245_0,w245_1,w245_2,w245_3,w245_4,w245_5]
private theorem cov245 : dfaShardWords suffix245 6 = bucket245 := by decide +kernel
theorem close245 (v : List Int) (hv : v ∈ dfaShardWords suffix245 6) : ClosedSkeleton12 v := by
  rw [cov245] at hv
  simp only [bucket245,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k245_0
  · exact hv.symm ▸ k245_1
  · exact hv.symm ▸ k245_2
  · exact hv.symm ▸ k245_3
  · exact hv.symm ▸ k245_4
  · exact hv.symm ▸ k245_5
#print axioms close245
end AK3.Cost13.Batch
