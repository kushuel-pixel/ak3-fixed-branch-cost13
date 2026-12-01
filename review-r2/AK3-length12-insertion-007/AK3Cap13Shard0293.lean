import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix293 : List Int := [6,1,-6,-6,1,1]
private def w293_0 : List Int := [1,1,6,-1,-1,-1,6,1,-6,-6,1,1]
private theorem k293_0 : ClosedSkeleton12 w293_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w293_1 : List Int := [1,6,-1,-6,-1,-1,6,1,-6,-6,1,1]
private theorem k293_1 : ClosedSkeleton12 w293_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w293_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w293_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w293_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w293_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w293_1 28 (by decide +kernel))
private def w293_2 : List Int := [-1,-6,-6,1,-6,-1,6,1,-6,-6,1,1]
private theorem k293_2 : ClosedSkeleton12 w293_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w293_3 : List Int := [-1,-6,-6,1,6,-1,6,1,-6,-6,1,1]
private theorem k293_3 : ClosedSkeleton12 w293_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w293_4 : List Int := [1,1,6,1,1,1,6,1,-6,-6,1,1]
private theorem k293_4 : ClosedSkeleton12 w293_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w293_5 : List Int := [-1,6,1,-6,1,1,6,1,-6,-6,1,1]
private theorem k293_5 : ClosedSkeleton12 w293_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w293_6 : List Int := [-1,6,1,6,1,1,6,1,-6,-6,1,1]
private theorem k293_6 : ClosedSkeleton12 w293_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w293_7 : List Int := [1,-6,-6,-1,-6,1,6,1,-6,-6,1,1]
private theorem k293_7 : ClosedSkeleton12 w293_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w293_8 : List Int := [1,-6,-6,-6,1,6,6,1,-6,-6,1,1]
private theorem k293_8 : ClosedSkeleton12 w293_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w293_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w293_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w293_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w293_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w293_8 28 (by decide +kernel))
private def w293_9 : List Int := [1,6,6,6,1,6,6,1,-6,-6,1,1]
private theorem k293_9 : ClosedSkeleton12 w293_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket293 : List (List Int) := [w293_0,w293_1,w293_2,w293_3,w293_4,w293_5,w293_6,w293_7,w293_8,w293_9]
private theorem cov293 : dfaShardWords suffix293 6 = bucket293 := by decide +kernel
theorem close293 (v : List Int) (hv : v ∈ dfaShardWords suffix293 6) : ClosedSkeleton12 v := by
  rw [cov293] at hv
  simp only [bucket293,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k293_0
  · exact hv.symm ▸ k293_1
  · exact hv.symm ▸ k293_2
  · exact hv.symm ▸ k293_3
  · exact hv.symm ▸ k293_4
  · exact hv.symm ▸ k293_5
  · exact hv.symm ▸ k293_6
  · exact hv.symm ▸ k293_7
  · exact hv.symm ▸ k293_8
  · exact hv.symm ▸ k293_9
#print axioms close293
end AK3.Cost13.Batch
