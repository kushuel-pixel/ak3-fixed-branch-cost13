import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix223 : List Int := [1,6,-1,6,6,-1]
private def w223_0 : List Int := [6,-1,-1,-6,1,1,1,6,-1,6,6,-1]
private theorem k223_0 : ClosedSkeleton12 w223_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w223_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w223_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w223_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w223_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w223_0 28 (by decide +kernel))
private def w223_1 : List Int := [-6,-1,-6,-1,-6,1,1,6,-1,6,6,-1]
private theorem k223_1 : ClosedSkeleton12 w223_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w223_2 : List Int := [-1,6,1,1,-6,1,1,6,-1,6,6,-1]
private theorem k223_2 : ClosedSkeleton12 w223_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w223_3 : List Int := [1,6,1,1,6,1,1,6,-1,6,6,-1]
private theorem k223_3 : ClosedSkeleton12 w223_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w223_4 : List Int := [6,1,6,1,6,1,1,6,-1,6,6,-1]
private theorem k223_4 : ClosedSkeleton12 w223_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w223_5 : List Int := [-6,1,1,1,1,-6,1,6,-1,6,6,-1]
private theorem k223_5 : ClosedSkeleton12 w223_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w223_6 : List Int := [1,1,-6,1,1,-6,1,6,-1,6,6,-1]
private theorem k223_6 : ClosedSkeleton12 w223_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w223_7 : List Int := [-6,1,-6,-6,-1,6,1,6,-1,6,6,-1]
private theorem k223_7 : ClosedSkeleton12 w223_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w223_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w223_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w223_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w223_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w223_7 28 (by decide +kernel))
private def w223_8 : List Int := [-1,-6,-1,6,-1,6,1,6,-1,6,6,-1]
private theorem k223_8 : ClosedSkeleton12 w223_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w223_9 : List Int := [-6,1,-6,-6,1,6,1,6,-1,6,6,-1]
private theorem k223_9 : ClosedSkeleton12 w223_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w223_10 : List Int := [-1,-6,-1,6,1,6,1,6,-1,6,6,-1]
private theorem k223_10 : ClosedSkeleton12 w223_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w223_11 : List Int := [6,6,-1,-1,6,6,1,6,-1,6,6,-1]
private theorem k223_11 : ClosedSkeleton12 w223_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w223_12 : List Int := [-1,6,6,-1,6,6,1,6,-1,6,6,-1]
private theorem k223_12 : ClosedSkeleton12 w223_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket223 : List (List Int) := [w223_0,w223_1,w223_2,w223_3,w223_4,w223_5,w223_6,w223_7,w223_8,w223_9,w223_10,w223_11,w223_12]
private theorem cov223 : dfaShardWords suffix223 6 = bucket223 := by decide +kernel
theorem close223 (v : List Int) (hv : v ∈ dfaShardWords suffix223 6) : ClosedSkeleton12 v := by
  rw [cov223] at hv
  simp only [bucket223,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k223_0
  · exact hv.symm ▸ k223_1
  · exact hv.symm ▸ k223_2
  · exact hv.symm ▸ k223_3
  · exact hv.symm ▸ k223_4
  · exact hv.symm ▸ k223_5
  · exact hv.symm ▸ k223_6
  · exact hv.symm ▸ k223_7
  · exact hv.symm ▸ k223_8
  · exact hv.symm ▸ k223_9
  · exact hv.symm ▸ k223_10
  · exact hv.symm ▸ k223_11
  · exact hv.symm ▸ k223_12
#print axioms close223
end AK3.Cost13.Batch
