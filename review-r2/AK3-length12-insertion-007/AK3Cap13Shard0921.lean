import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix921 : List Int := [-1,-6,1,1,6,6]
private def w921_0 : List Int := [6,6,-1,6,6,-1,-1,-6,1,1,6,6]
private theorem k921_0 : ClosedSkeleton12 w921_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w921_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w921_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w921_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w921_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w921_0 28 (by decide +kernel))
private def w921_1 : List Int := [-1,6,6,6,6,-1,-1,-6,1,1,6,6]
private theorem k921_1 : ClosedSkeleton12 w921_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w921_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w921_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w921_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w921_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w921_1 28 (by decide +kernel))
private def w921_2 : List Int := [1,-6,-1,-6,-1,-6,-1,-6,1,1,6,6]
private theorem k921_2 : ClosedSkeleton12 w921_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w921_3 : List Int := [1,-6,1,-6,-1,-6,-1,-6,1,1,6,6]
private theorem k921_3 : ClosedSkeleton12 w921_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w921_4 : List Int := [-1,-1,6,1,1,-6,-1,-6,1,1,6,6]
private theorem k921_4 : ClosedSkeleton12 w921_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w921_5 : List Int := [6,1,-6,-6,1,-6,-1,-6,1,1,6,6]
private theorem k921_5 : ClosedSkeleton12 w921_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w921_6 : List Int := [-1,-6,-1,-6,-1,6,-1,-6,1,1,6,6]
private theorem k921_6 : ClosedSkeleton12 w921_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w921_7 : List Int := [-6,1,6,6,-1,6,-1,-6,1,1,6,6]
private theorem k921_7 : ClosedSkeleton12 w921_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w921_8 : List Int := [1,6,1,6,1,6,-1,-6,1,1,6,6]
private theorem k921_8 : ClosedSkeleton12 w921_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w921_9 : List Int := [6,1,6,6,1,6,-1,-6,1,1,6,6]
private theorem k921_9 : ClosedSkeleton12 w921_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w921_10 : List Int := [1,-6,-6,-1,6,6,-1,-6,1,1,6,6]
private theorem k921_10 : ClosedSkeleton12 w921_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket921 : List (List Int) := [w921_0,w921_1,w921_2,w921_3,w921_4,w921_5,w921_6,w921_7,w921_8,w921_9,w921_10]
private theorem cov921 : dfaShardWords suffix921 6 = bucket921 := by decide +kernel
theorem close921 (v : List Int) (hv : v ∈ dfaShardWords suffix921 6) : ClosedSkeleton12 v := by
  rw [cov921] at hv
  simp only [bucket921,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k921_0
  · exact hv.symm ▸ k921_1
  · exact hv.symm ▸ k921_2
  · exact hv.symm ▸ k921_3
  · exact hv.symm ▸ k921_4
  · exact hv.symm ▸ k921_5
  · exact hv.symm ▸ k921_6
  · exact hv.symm ▸ k921_7
  · exact hv.symm ▸ k921_8
  · exact hv.symm ▸ k921_9
  · exact hv.symm ▸ k921_10
#print axioms close921
end AK3.Cost13.Batch
