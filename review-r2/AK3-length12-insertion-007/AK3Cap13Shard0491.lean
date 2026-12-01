import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix491 : List Int := [-6,-6,-1,-1,-1,-6]
private def w491_0 : List Int := [6,-1,-6,1,-6,-1,-6,-6,-1,-1,-1,-6]
private theorem k491_0 : ClosedSkeleton12 w491_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w491_1 : List Int := [6,-1,6,1,-6,-1,-6,-6,-1,-1,-1,-6]
private theorem k491_1 : ClosedSkeleton12 w491_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w491_2 : List Int := [-1,-6,-1,-1,6,-1,-6,-6,-1,-1,-1,-6]
private theorem k491_2 : ClosedSkeleton12 w491_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w491_3 : List Int := [6,1,6,-1,-6,1,-6,-6,-1,-1,-1,-6]
private theorem k491_3 : ClosedSkeleton12 w491_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w491_4 : List Int := [1,-6,-1,-1,6,1,-6,-6,-1,-1,-1,-6]
private theorem k491_4 : ClosedSkeleton12 w491_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w491_5 : List Int := [1,-6,1,1,6,1,-6,-6,-1,-1,-1,-6]
private theorem k491_5 : ClosedSkeleton12 w491_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w491_6 : List Int := [-1,6,1,-6,-1,-6,-6,-6,-1,-1,-1,-6]
private theorem k491_6 : ClosedSkeleton12 w491_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w491_7 : List Int := [-1,6,1,6,-1,-6,-6,-6,-1,-1,-1,-6]
private theorem k491_7 : ClosedSkeleton12 w491_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w491_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w491_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w491_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w491_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w491_7 28 (by decide +kernel))
private def w491_8 : List Int := [1,6,-1,-6,1,-6,-6,-6,-1,-1,-1,-6]
private theorem k491_8 : ClosedSkeleton12 w491_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w491_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w491_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w491_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w491_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w491_8 28 (by decide +kernel))
private def w491_9 : List Int := [6,6,1,1,-6,-6,-6,-6,-1,-1,-1,-6]
private theorem k491_9 : ClosedSkeleton12 w491_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket491 : List (List Int) := [w491_0,w491_1,w491_2,w491_3,w491_4,w491_5,w491_6,w491_7,w491_8,w491_9]
private theorem cov491 : dfaShardWords suffix491 6 = bucket491 := by decide +kernel
theorem close491 (v : List Int) (hv : v ∈ dfaShardWords suffix491 6) : ClosedSkeleton12 v := by
  rw [cov491] at hv
  simp only [bucket491,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k491_0
  · exact hv.symm ▸ k491_1
  · exact hv.symm ▸ k491_2
  · exact hv.symm ▸ k491_3
  · exact hv.symm ▸ k491_4
  · exact hv.symm ▸ k491_5
  · exact hv.symm ▸ k491_6
  · exact hv.symm ▸ k491_7
  · exact hv.symm ▸ k491_8
  · exact hv.symm ▸ k491_9
#print axioms close491
end AK3.Cost13.Batch
