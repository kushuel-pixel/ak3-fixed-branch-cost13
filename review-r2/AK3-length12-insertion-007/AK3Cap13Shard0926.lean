import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix926 : List Int := [6,6,1,1,6,6]
private def w926_0 : List Int := [6,6,-1,-6,-1,-1,6,6,1,1,6,6]
private theorem k926_0 : ClosedSkeleton12 w926_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w926_1 : List Int := [-1,-1,6,-1,-6,-1,6,6,1,1,6,6]
private theorem k926_1 : ClosedSkeleton12 w926_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w926_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w926_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w926_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w926_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w926_1 28 (by decide +kernel))
private def w926_2 : List Int := [1,6,-1,6,6,-1,6,6,1,1,6,6]
private theorem k926_2 : ClosedSkeleton12 w926_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w926_3 : List Int := [-1,6,1,1,1,1,6,6,1,1,6,6]
private theorem k926_3 : ClosedSkeleton12 w926_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w926_4 : List Int := [-6,-6,-6,-1,6,1,6,6,1,1,6,6]
private theorem k926_4 : ClosedSkeleton12 w926_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w926_5 : List Int := [6,6,6,-1,6,1,6,6,1,1,6,6]
private theorem k926_5 : ClosedSkeleton12 w926_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w926_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w926_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w926_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w926_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w926_5 28 (by decide +kernel))
private def w926_6 : List Int := [-1,-6,-6,-1,-1,6,6,6,1,1,6,6]
private theorem k926_6 : ClosedSkeleton12 w926_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w926_7 : List Int := [-6,1,1,-6,1,6,6,6,1,1,6,6]
private theorem k926_7 : ClosedSkeleton12 w926_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w926_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w926_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w926_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w926_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w926_7 28 (by decide +kernel))
private def w926_8 : List Int := [1,1,-6,-6,1,6,6,6,1,1,6,6]
private theorem k926_8 : ClosedSkeleton12 w926_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w926_9 : List Int := [-1,6,-1,-1,6,6,6,6,1,1,6,6]
private theorem k926_9 : ClosedSkeleton12 w926_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w926_10 : List Int := [-6,-1,-6,1,6,6,6,6,1,1,6,6]
private theorem k926_10 : ClosedSkeleton12 w926_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket926 : List (List Int) := [w926_0,w926_1,w926_2,w926_3,w926_4,w926_5,w926_6,w926_7,w926_8,w926_9,w926_10]
private theorem cov926 : dfaShardWords suffix926 6 = bucket926 := by decide +kernel
theorem close926 (v : List Int) (hv : v ∈ dfaShardWords suffix926 6) : ClosedSkeleton12 v := by
  rw [cov926] at hv
  simp only [bucket926,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k926_0
  · exact hv.symm ▸ k926_1
  · exact hv.symm ▸ k926_2
  · exact hv.symm ▸ k926_3
  · exact hv.symm ▸ k926_4
  · exact hv.symm ▸ k926_5
  · exact hv.symm ▸ k926_6
  · exact hv.symm ▸ k926_7
  · exact hv.symm ▸ k926_8
  · exact hv.symm ▸ k926_9
  · exact hv.symm ▸ k926_10
#print axioms close926
end AK3.Cost13.Batch
