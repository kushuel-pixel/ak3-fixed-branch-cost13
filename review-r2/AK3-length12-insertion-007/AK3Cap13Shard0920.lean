import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix920 : List Int := [6,1,1,1,6,6]
private def w920_0 : List Int := [1,-6,-1,6,-1,-1,6,1,1,1,6,6]
private theorem k920_0 : ClosedSkeleton12 w920_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w920_1 : List Int := [1,-6,1,6,-1,-1,6,1,1,1,6,6]
private theorem k920_1 : ClosedSkeleton12 w920_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w920_2 : List Int := [-1,6,6,1,6,-1,6,1,1,1,6,6]
private theorem k920_2 : ClosedSkeleton12 w920_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w920_3 : List Int := [-1,-6,1,6,1,1,6,1,1,1,6,6]
private theorem k920_3 : ClosedSkeleton12 w920_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w920_4 : List Int := [-1,-1,-6,-6,-6,1,6,1,1,1,6,6]
private theorem k920_4 : ClosedSkeleton12 w920_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w920_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w920_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w920_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w920_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w920_4 28 (by decide +kernel))
private def w920_5 : List Int := [1,6,6,-1,6,1,6,1,1,1,6,6]
private theorem k920_5 : ClosedSkeleton12 w920_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w920_6 : List Int := [1,6,6,1,6,1,6,1,1,1,6,6]
private theorem k920_6 : ClosedSkeleton12 w920_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w920_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w920_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w920_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w920_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w920_6 28 (by decide +kernel))
private def w920_7 : List Int := [-1,-1,6,6,6,1,6,1,1,1,6,6]
private theorem k920_7 : ClosedSkeleton12 w920_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w920_8 : List Int := [-1,-6,-1,-1,-1,6,6,1,1,1,6,6]
private theorem k920_8 : ClosedSkeleton12 w920_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w920_9 : List Int := [-1,-1,-1,-6,-1,6,6,1,1,1,6,6]
private theorem k920_9 : ClosedSkeleton12 w920_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w920_10 : List Int := [1,1,1,-6,-1,6,6,1,1,1,6,6]
private theorem k920_10 : ClosedSkeleton12 w920_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w920_11 : List Int := [-1,-6,1,1,1,6,6,1,1,1,6,6]
private theorem k920_11 : ClosedSkeleton12 w920_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w920_12 : List Int := [-6,-1,6,6,6,6,6,1,1,1,6,6]
private theorem k920_12 : ClosedSkeleton12 w920_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w920_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w920_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w920_12 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w920_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w920_12 28 (by decide +kernel))
def bucket920 : List (List Int) := [w920_0,w920_1,w920_2,w920_3,w920_4,w920_5,w920_6,w920_7,w920_8,w920_9,w920_10,w920_11,w920_12]
private theorem cov920 : dfaShardWords suffix920 6 = bucket920 := by decide +kernel
theorem close920 (v : List Int) (hv : v ∈ dfaShardWords suffix920 6) : ClosedSkeleton12 v := by
  rw [cov920] at hv
  simp only [bucket920,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k920_0
  · exact hv.symm ▸ k920_1
  · exact hv.symm ▸ k920_2
  · exact hv.symm ▸ k920_3
  · exact hv.symm ▸ k920_4
  · exact hv.symm ▸ k920_5
  · exact hv.symm ▸ k920_6
  · exact hv.symm ▸ k920_7
  · exact hv.symm ▸ k920_8
  · exact hv.symm ▸ k920_9
  · exact hv.symm ▸ k920_10
  · exact hv.symm ▸ k920_11
  · exact hv.symm ▸ k920_12
#print axioms close920
end AK3.Cost13.Batch
