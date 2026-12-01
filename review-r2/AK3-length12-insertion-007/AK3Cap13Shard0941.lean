import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix941 : List Int := [6,1,6,1,6,6]
private def w941_0 : List Int := [-1,-1,-6,-6,-1,-1,6,1,6,1,6,6]
private theorem k941_0 : ClosedSkeleton12 w941_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w941_1 : List Int := [-6,1,-6,-1,-6,-1,6,1,6,1,6,6]
private theorem k941_1 : ClosedSkeleton12 w941_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w941_2 : List Int := [6,1,-6,1,-6,-1,6,1,6,1,6,6]
private theorem k941_2 : ClosedSkeleton12 w941_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w941_3 : List Int := [-6,-1,-6,-1,6,-1,6,1,6,1,6,6]
private theorem k941_3 : ClosedSkeleton12 w941_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w941_4 : List Int := [-1,6,1,1,6,-1,6,1,6,1,6,6]
private theorem k941_4 : ClosedSkeleton12 w941_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w941_5 : List Int := [1,-6,-1,-1,-6,1,6,1,6,1,6,6]
private theorem k941_5 : ClosedSkeleton12 w941_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w941_6 : List Int := [1,-6,1,1,-6,1,6,1,6,1,6,6]
private theorem k941_6 : ClosedSkeleton12 w941_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w941_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w941_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w941_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w941_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w941_6 28 (by decide +kernel))
private def w941_7 : List Int := [-6,-1,6,-1,6,1,6,1,6,1,6,6]
private theorem k941_7 : ClosedSkeleton12 w941_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w941_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w941_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w941_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w941_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w941_7 28 (by decide +kernel))
private def w941_8 : List Int := [1,6,6,6,6,1,6,1,6,1,6,6]
private theorem k941_8 : ClosedSkeleton12 w941_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w941_9 : List Int := [6,-1,-6,-6,-1,6,6,1,6,1,6,6]
private theorem k941_9 : ClosedSkeleton12 w941_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w941_10 : List Int := [6,-1,6,6,-1,6,6,1,6,1,6,6]
private theorem k941_10 : ClosedSkeleton12 w941_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w941_11 : List Int := [6,1,1,1,1,6,6,1,6,1,6,6]
private theorem k941_11 : ClosedSkeleton12 w941_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w941_12 : List Int := [-1,-6,1,-6,1,6,6,1,6,1,6,6]
private theorem k941_12 : ClosedSkeleton12 w941_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w941_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w941_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w941_12 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w941_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w941_12 28 (by decide +kernel))
def bucket941 : List (List Int) := [w941_0,w941_1,w941_2,w941_3,w941_4,w941_5,w941_6,w941_7,w941_8,w941_9,w941_10,w941_11,w941_12]
private theorem cov941 : dfaShardWords suffix941 6 = bucket941 := by decide +kernel
theorem close941 (v : List Int) (hv : v ∈ dfaShardWords suffix941 6) : ClosedSkeleton12 v := by
  rw [cov941] at hv
  simp only [bucket941,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k941_0
  · exact hv.symm ▸ k941_1
  · exact hv.symm ▸ k941_2
  · exact hv.symm ▸ k941_3
  · exact hv.symm ▸ k941_4
  · exact hv.symm ▸ k941_5
  · exact hv.symm ▸ k941_6
  · exact hv.symm ▸ k941_7
  · exact hv.symm ▸ k941_8
  · exact hv.symm ▸ k941_9
  · exact hv.symm ▸ k941_10
  · exact hv.symm ▸ k941_11
  · exact hv.symm ▸ k941_12
#print axioms close941
end AK3.Cost13.Batch
