import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix294 : List Int := [-1,-6,-6,-6,1,1]
private def w294_0 : List Int := [6,6,-1,-6,-6,-1,-1,-6,-6,-6,1,1]
private theorem k294_0 : ClosedSkeleton12 w294_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w294_1 : List Int := [6,1,-6,-6,-1,-6,-1,-6,-6,-6,1,1]
private theorem k294_1 : ClosedSkeleton12 w294_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w294_2 : List Int := [-1,6,-1,6,1,-6,-1,-6,-6,-6,1,1]
private theorem k294_2 : ClosedSkeleton12 w294_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w294_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w294_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w294_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w294_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w294_2 28 (by decide +kernel))
private def w294_3 : List Int := [1,6,6,-1,-6,-6,-1,-6,-6,-6,1,1]
private theorem k294_3 : ClosedSkeleton12 w294_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w294_4 : List Int := [1,6,6,1,-6,-6,-1,-6,-6,-6,1,1]
private theorem k294_4 : ClosedSkeleton12 w294_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w294_5 : List Int := [-1,-1,-6,-1,-1,6,-1,-6,-6,-6,1,1]
private theorem k294_5 : ClosedSkeleton12 w294_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w294_6 : List Int := [-1,-1,-6,1,1,6,-1,-6,-6,-6,1,1]
private theorem k294_6 : ClosedSkeleton12 w294_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket294 : List (List Int) := [w294_0,w294_1,w294_2,w294_3,w294_4,w294_5,w294_6]
private theorem cov294 : dfaShardWords suffix294 6 = bucket294 := by decide +kernel
theorem close294 (v : List Int) (hv : v ∈ dfaShardWords suffix294 6) : ClosedSkeleton12 v := by
  rw [cov294] at hv
  simp only [bucket294,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k294_0
  · exact hv.symm ▸ k294_1
  · exact hv.symm ▸ k294_2
  · exact hv.symm ▸ k294_3
  · exact hv.symm ▸ k294_4
  · exact hv.symm ▸ k294_5
  · exact hv.symm ▸ k294_6
#print axioms close294
end AK3.Cost13.Batch
