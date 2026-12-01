import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix466 : List Int := [1,6,-1,6,6,1]
private def w466_0 : List Int := [-6,-6,-1,-6,-6,1,1,6,-1,6,6,1]
private theorem k466_0 : ClosedSkeleton12 w466_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w466_1 : List Int := [-6,-6,-1,6,6,1,1,6,-1,6,6,1]
private theorem k466_1 : ClosedSkeleton12 w466_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w466_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w466_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w466_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w466_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w466_1 28 (by decide +kernel))
private def w466_2 : List Int := [1,1,-6,-1,-1,-6,1,6,-1,6,6,1]
private theorem k466_2 : ClosedSkeleton12 w466_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w466_3 : List Int := [1,-6,-1,6,-1,6,1,6,-1,6,6,1]
private theorem k466_3 : ClosedSkeleton12 w466_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w466_4 : List Int := [1,-6,1,6,-1,6,1,6,-1,6,6,1]
private theorem k466_4 : ClosedSkeleton12 w466_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w466_5 : List Int := [-6,-1,-6,-6,1,6,1,6,-1,6,6,1]
private theorem k466_5 : ClosedSkeleton12 w466_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w466_6 : List Int := [-1,6,6,1,6,6,1,6,-1,6,6,1]
private theorem k466_6 : ClosedSkeleton12 w466_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket466 : List (List Int) := [w466_0,w466_1,w466_2,w466_3,w466_4,w466_5,w466_6]
private theorem cov466 : dfaShardWords suffix466 6 = bucket466 := by decide +kernel
theorem close466 (v : List Int) (hv : v ∈ dfaShardWords suffix466 6) : ClosedSkeleton12 v := by
  rw [cov466] at hv
  simp only [bucket466,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k466_0
  · exact hv.symm ▸ k466_1
  · exact hv.symm ▸ k466_2
  · exact hv.symm ▸ k466_3
  · exact hv.symm ▸ k466_4
  · exact hv.symm ▸ k466_5
  · exact hv.symm ▸ k466_6
#print axioms close466
end AK3.Cost13.Batch
