import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix893 : List Int := [6,-1,-1,-1,6,6]
private def w893_0 : List Int := [1,-6,-1,6,-1,-1,6,-1,-1,-1,6,6]
private theorem k893_0 : ClosedSkeleton12 w893_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w893_1 : List Int := [1,-6,1,6,-1,-1,6,-1,-1,-1,6,6]
private theorem k893_1 : ClosedSkeleton12 w893_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w893_2 : List Int := [-1,6,6,1,6,-1,6,-1,-1,-1,6,6]
private theorem k893_2 : ClosedSkeleton12 w893_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w893_3 : List Int := [-1,-6,1,6,1,1,6,-1,-1,-1,6,6]
private theorem k893_3 : ClosedSkeleton12 w893_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w893_4 : List Int := [-1,-1,-6,-6,-6,1,6,-1,-1,-1,6,6]
private theorem k893_4 : ClosedSkeleton12 w893_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w893_5 : List Int := [1,6,6,-1,6,1,6,-1,-1,-1,6,6]
private theorem k893_5 : ClosedSkeleton12 w893_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w893_6 : List Int := [1,6,6,1,6,1,6,-1,-1,-1,6,6]
private theorem k893_6 : ClosedSkeleton12 w893_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w893_7 : List Int := [-1,-1,6,6,6,1,6,-1,-1,-1,6,6]
private theorem k893_7 : ClosedSkeleton12 w893_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w893_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w893_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w893_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w893_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w893_7 28 (by decide +kernel))
private def w893_8 : List Int := [-1,-6,-1,-1,-1,6,6,-1,-1,-1,6,6]
private theorem k893_8 : ClosedSkeleton12 w893_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w893_9 : List Int := [-1,-1,-1,-6,-1,6,6,-1,-1,-1,6,6]
private theorem k893_9 : ClosedSkeleton12 w893_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w893_10 : List Int := [1,1,1,-6,-1,6,6,-1,-1,-1,6,6]
private theorem k893_10 : ClosedSkeleton12 w893_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w893_11 : List Int := [-1,-6,1,1,1,6,6,-1,-1,-1,6,6]
private theorem k893_11 : ClosedSkeleton12 w893_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w893_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w893_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w893_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w893_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w893_11 28 (by decide +kernel))
private def w893_12 : List Int := [-6,-1,6,6,6,6,6,-1,-1,-1,6,6]
private theorem k893_12 : ClosedSkeleton12 w893_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket893 : List (List Int) := [w893_0,w893_1,w893_2,w893_3,w893_4,w893_5,w893_6,w893_7,w893_8,w893_9,w893_10,w893_11,w893_12]
private theorem cov893 : dfaShardWords suffix893 6 = bucket893 := by decide +kernel
theorem close893 (v : List Int) (hv : v ∈ dfaShardWords suffix893 6) : ClosedSkeleton12 v := by
  rw [cov893] at hv
  simp only [bucket893,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k893_0
  · exact hv.symm ▸ k893_1
  · exact hv.symm ▸ k893_2
  · exact hv.symm ▸ k893_3
  · exact hv.symm ▸ k893_4
  · exact hv.symm ▸ k893_5
  · exact hv.symm ▸ k893_6
  · exact hv.symm ▸ k893_7
  · exact hv.symm ▸ k893_8
  · exact hv.symm ▸ k893_9
  · exact hv.symm ▸ k893_10
  · exact hv.symm ▸ k893_11
  · exact hv.symm ▸ k893_12
#print axioms close893
end AK3.Cost13.Batch
