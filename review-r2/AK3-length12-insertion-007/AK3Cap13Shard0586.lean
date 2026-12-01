import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix586 : List Int := [-6,-1,6,1,1,-6]
private def w586_0 : List Int := [6,1,-6,-6,-1,-1,-6,-1,6,1,1,-6]
private theorem k586_0 : ClosedSkeleton12 w586_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w586_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w586_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w586_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w586_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w586_0 28 (by decide +kernel))
private def w586_1 : List Int := [1,6,6,-1,-6,-1,-6,-1,6,1,1,-6]
private theorem k586_1 : ClosedSkeleton12 w586_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w586_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w586_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w586_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w586_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w586_1 28 (by decide +kernel))
private def w586_2 : List Int := [1,6,6,1,-6,-1,-6,-1,6,1,1,-6]
private theorem k586_2 : ClosedSkeleton12 w586_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w586_3 : List Int := [1,1,1,1,6,-1,-6,-1,6,1,1,-6]
private theorem k586_3 : ClosedSkeleton12 w586_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w586_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w586_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w586_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w586_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w586_3 28 (by decide +kernel))
private def w586_4 : List Int := [1,-6,-1,-6,1,1,-6,-1,6,1,1,-6]
private theorem k586_4 : ClosedSkeleton12 w586_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w586_5 : List Int := [1,-6,1,-6,1,1,-6,-1,6,1,1,-6]
private theorem k586_5 : ClosedSkeleton12 w586_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w586_6 : List Int := [6,-1,-1,-6,-6,1,-6,-1,6,1,1,-6]
private theorem k586_6 : ClosedSkeleton12 w586_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w586_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w586_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w586_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w586_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w586_6 28 (by decide +kernel))
private def w586_7 : List Int := [-6,-6,-1,-1,6,1,-6,-1,6,1,1,-6]
private theorem k586_7 : ClosedSkeleton12 w586_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w586_8 : List Int := [6,1,-6,-1,-1,-6,-6,-1,6,1,1,-6]
private theorem k586_8 : ClosedSkeleton12 w586_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w586_9 : List Int := [6,6,1,-6,-1,-6,-6,-1,6,1,1,-6]
private theorem k586_9 : ClosedSkeleton12 w586_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w586_10 : List Int := [-6,1,-6,1,1,-6,-6,-1,6,1,1,-6]
private theorem k586_10 : ClosedSkeleton12 w586_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w586_11 : List Int := [-6,-6,1,-6,1,-6,-6,-1,6,1,1,-6]
private theorem k586_11 : ClosedSkeleton12 w586_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w586_12 : List Int := [1,1,6,-1,-6,-6,-6,-1,6,1,1,-6]
private theorem k586_12 : ClosedSkeleton12 w586_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w586_13 : List Int := [1,6,-1,-6,-6,-6,-6,-1,6,1,1,-6]
private theorem k586_13 : ClosedSkeleton12 w586_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket586 : List (List Int) := [w586_0,w586_1,w586_2,w586_3,w586_4,w586_5,w586_6,w586_7,w586_8,w586_9,w586_10,w586_11,w586_12,w586_13]
private theorem cov586 : dfaShardWords suffix586 6 = bucket586 := by decide +kernel
theorem close586 (v : List Int) (hv : v ∈ dfaShardWords suffix586 6) : ClosedSkeleton12 v := by
  rw [cov586] at hv
  simp only [bucket586,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k586_0
  · exact hv.symm ▸ k586_1
  · exact hv.symm ▸ k586_2
  · exact hv.symm ▸ k586_3
  · exact hv.symm ▸ k586_4
  · exact hv.symm ▸ k586_5
  · exact hv.symm ▸ k586_6
  · exact hv.symm ▸ k586_7
  · exact hv.symm ▸ k586_8
  · exact hv.symm ▸ k586_9
  · exact hv.symm ▸ k586_10
  · exact hv.symm ▸ k586_11
  · exact hv.symm ▸ k586_12
  · exact hv.symm ▸ k586_13
#print axioms close586
end AK3.Cost13.Batch
