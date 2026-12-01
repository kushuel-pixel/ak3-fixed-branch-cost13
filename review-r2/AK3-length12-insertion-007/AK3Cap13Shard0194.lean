import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix194 : List Int := [-6,-6,1,1,6,-1]
private def w194_0 : List Int := [-1,6,-1,-6,-1,-1,-6,-6,1,1,6,-1]
private theorem k194_0 : ClosedSkeleton12 w194_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w194_1 : List Int := [1,6,-1,6,-1,-1,-6,-6,1,1,6,-1]
private theorem k194_1 : ClosedSkeleton12 w194_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w194_2 : List Int := [-6,-6,-1,-1,-6,-1,-6,-6,1,1,6,-1]
private theorem k194_2 : ClosedSkeleton12 w194_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w194_3 : List Int := [1,-6,-6,1,6,-1,-6,-6,1,1,6,-1]
private theorem k194_3 : ClosedSkeleton12 w194_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w194_4 : List Int := [6,-1,-1,6,6,-1,-6,-6,1,1,6,-1]
private theorem k194_4 : ClosedSkeleton12 w194_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w194_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w194_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w194_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w194_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w194_4 28 (by decide +kernel))
private def w194_5 : List Int := [1,6,1,6,1,1,-6,-6,1,1,6,-1]
private theorem k194_5 : ClosedSkeleton12 w194_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w194_6 : List Int := [6,1,6,6,1,1,-6,-6,1,1,6,-1]
private theorem k194_6 : ClosedSkeleton12 w194_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w194_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w194_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w194_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w194_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w194_6 28 (by decide +kernel))
private def w194_7 : List Int := [-1,-6,-6,-1,-6,1,-6,-6,1,1,6,-1]
private theorem k194_7 : ClosedSkeleton12 w194_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w194_8 : List Int := [1,-6,-6,-1,6,1,-6,-6,1,1,6,-1]
private theorem k194_8 : ClosedSkeleton12 w194_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w194_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w194_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w194_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w194_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w194_8 28 (by decide +kernel))
private def w194_9 : List Int := [-1,-1,-1,-6,1,-6,-6,-6,1,1,6,-1]
private theorem k194_9 : ClosedSkeleton12 w194_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w194_10 : List Int := [1,1,1,-6,1,-6,-6,-6,1,1,6,-1]
private theorem k194_10 : ClosedSkeleton12 w194_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w194_11 : List Int := [-6,1,-6,-6,-6,-6,-6,-6,1,1,6,-1]
private theorem k194_11 : ClosedSkeleton12 w194_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket194 : List (List Int) := [w194_0,w194_1,w194_2,w194_3,w194_4,w194_5,w194_6,w194_7,w194_8,w194_9,w194_10,w194_11]
private theorem cov194 : dfaShardWords suffix194 6 = bucket194 := by decide +kernel
theorem close194 (v : List Int) (hv : v ∈ dfaShardWords suffix194 6) : ClosedSkeleton12 v := by
  rw [cov194] at hv
  simp only [bucket194,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k194_0
  · exact hv.symm ▸ k194_1
  · exact hv.symm ▸ k194_2
  · exact hv.symm ▸ k194_3
  · exact hv.symm ▸ k194_4
  · exact hv.symm ▸ k194_5
  · exact hv.symm ▸ k194_6
  · exact hv.symm ▸ k194_7
  · exact hv.symm ▸ k194_8
  · exact hv.symm ▸ k194_9
  · exact hv.symm ▸ k194_10
  · exact hv.symm ▸ k194_11
#print axioms close194
end AK3.Cost13.Batch
