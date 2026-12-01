import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix193 : List Int := [1,-6,1,1,6,-1]
private def w193_0 : List Int := [-6,1,6,1,1,1,1,-6,1,1,6,-1]
private theorem k193_0 : ClosedSkeleton12 w193_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w193_1 : List Int := [6,6,1,6,1,1,1,-6,1,1,6,-1]
private theorem k193_1 : ClosedSkeleton12 w193_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w193_2 : List Int := [-1,-6,-1,-6,-6,1,1,-6,1,1,6,-1]
private theorem k193_2 : ClosedSkeleton12 w193_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w193_3 : List Int := [1,1,-6,-1,6,1,1,-6,1,1,6,-1]
private theorem k193_3 : ClosedSkeleton12 w193_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w193_4 : List Int := [6,-1,-1,-6,-1,-6,1,-6,1,1,6,-1]
private theorem k193_4 : ClosedSkeleton12 w193_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w193_5 : List Int := [-1,-6,1,1,-6,-6,1,-6,1,1,6,-1]
private theorem k193_5 : ClosedSkeleton12 w193_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w193_6 : List Int := [1,1,6,6,-1,6,1,-6,1,1,6,-1]
private theorem k193_6 : ClosedSkeleton12 w193_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w193_7 : List Int := [-1,6,6,1,1,6,1,-6,1,1,6,-1]
private theorem k193_7 : ClosedSkeleton12 w193_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w193_8 : List Int := [-6,-6,-6,-6,1,6,1,-6,1,1,6,-1]
private theorem k193_8 : ClosedSkeleton12 w193_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w193_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w193_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w193_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w193_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w193_8 28 (by decide +kernel))
private def w193_9 : List Int := [6,1,-6,-1,6,6,1,-6,1,1,6,-1]
private theorem k193_9 : ClosedSkeleton12 w193_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket193 : List (List Int) := [w193_0,w193_1,w193_2,w193_3,w193_4,w193_5,w193_6,w193_7,w193_8,w193_9]
private theorem cov193 : dfaShardWords suffix193 6 = bucket193 := by decide +kernel
theorem close193 (v : List Int) (hv : v ∈ dfaShardWords suffix193 6) : ClosedSkeleton12 v := by
  rw [cov193] at hv
  simp only [bucket193,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k193_0
  · exact hv.symm ▸ k193_1
  · exact hv.symm ▸ k193_2
  · exact hv.symm ▸ k193_3
  · exact hv.symm ▸ k193_4
  · exact hv.symm ▸ k193_5
  · exact hv.symm ▸ k193_6
  · exact hv.symm ▸ k193_7
  · exact hv.symm ▸ k193_8
  · exact hv.symm ▸ k193_9
#print axioms close193
end AK3.Cost13.Batch
