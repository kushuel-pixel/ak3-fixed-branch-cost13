import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix308 : List Int := [6,1,1,6,1,1]
private def w308_0 : List Int := [-6,1,-6,-1,-1,-1,6,1,1,6,1,1]
private theorem k308_0 : ClosedSkeleton12 w308_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w308_1 : List Int := [1,6,1,-6,-6,-1,6,1,1,6,1,1]
private theorem k308_1 : ClosedSkeleton12 w308_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w308_2 : List Int := [-1,-1,6,1,6,-1,6,1,1,6,1,1]
private theorem k308_2 : ClosedSkeleton12 w308_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w308_3 : List Int := [-6,1,-6,1,1,1,6,1,1,6,1,1]
private theorem k308_3 : ClosedSkeleton12 w308_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w308_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w308_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w308_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w308_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w308_3 28 (by decide +kernel))
private def w308_4 : List Int := [-6,-6,1,-6,1,1,6,1,1,6,1,1]
private theorem k308_4 : ClosedSkeleton12 w308_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w308_5 : List Int := [1,1,6,-1,-6,1,6,1,1,6,1,1]
private theorem k308_5 : ClosedSkeleton12 w308_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w308_6 : List Int := [1,6,-1,-6,-6,1,6,1,1,6,1,1]
private theorem k308_6 : ClosedSkeleton12 w308_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w308_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w308_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w308_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w308_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w308_6 28 (by decide +kernel))
private def w308_7 : List Int := [-1,-1,6,-1,6,1,6,1,1,6,1,1]
private theorem k308_7 : ClosedSkeleton12 w308_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w308_8 : List Int := [-1,6,-1,6,6,1,6,1,1,6,1,1]
private theorem k308_8 : ClosedSkeleton12 w308_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w308_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w308_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w308_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w308_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w308_8 28 (by decide +kernel))
private def w308_9 : List Int := [-6,-1,-1,6,-1,6,6,1,1,6,1,1]
private theorem k308_9 : ClosedSkeleton12 w308_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w308_10 : List Int := [-6,-1,-1,6,1,6,6,1,1,6,1,1]
private theorem k308_10 : ClosedSkeleton12 w308_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w308_11 : List Int := [-1,-6,1,1,6,6,6,1,1,6,1,1]
private theorem k308_11 : ClosedSkeleton12 w308_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket308 : List (List Int) := [w308_0,w308_1,w308_2,w308_3,w308_4,w308_5,w308_6,w308_7,w308_8,w308_9,w308_10,w308_11]
private theorem cov308 : dfaShardWords suffix308 6 = bucket308 := by decide +kernel
theorem close308 (v : List Int) (hv : v ∈ dfaShardWords suffix308 6) : ClosedSkeleton12 v := by
  rw [cov308] at hv
  simp only [bucket308,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k308_0
  · exact hv.symm ▸ k308_1
  · exact hv.symm ▸ k308_2
  · exact hv.symm ▸ k308_3
  · exact hv.symm ▸ k308_4
  · exact hv.symm ▸ k308_5
  · exact hv.symm ▸ k308_6
  · exact hv.symm ▸ k308_7
  · exact hv.symm ▸ k308_8
  · exact hv.symm ▸ k308_9
  · exact hv.symm ▸ k308_10
  · exact hv.symm ▸ k308_11
#print axioms close308
end AK3.Cost13.Batch
