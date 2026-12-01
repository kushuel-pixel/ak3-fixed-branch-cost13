import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix613 : List Int := [-6,-1,-6,-6,1,-6]
private def w613_0 : List Int := [-1,-6,-1,-1,-1,-1,-6,-1,-6,-6,1,-6]
private theorem k613_0 : ClosedSkeleton12 w613_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w613_1 : List Int := [-1,-1,-1,-6,-1,-1,-6,-1,-6,-6,1,-6]
private theorem k613_1 : ClosedSkeleton12 w613_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w613_2 : List Int := [1,1,1,-6,-1,-1,-6,-1,-6,-6,1,-6]
private theorem k613_2 : ClosedSkeleton12 w613_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w613_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w613_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w613_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w613_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w613_2 28 (by decide +kernel))
private def w613_3 : List Int := [-6,-6,-6,-1,-6,-1,-6,-1,-6,-6,1,-6]
private theorem k613_3 : ClosedSkeleton12 w613_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w613_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w613_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w613_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w613_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w613_3 28 (by decide +kernel))
private def w613_4 : List Int := [6,6,6,-1,-6,-1,-6,-1,-6,-6,1,-6]
private theorem k613_4 : ClosedSkeleton12 w613_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w613_5 : List Int := [-6,-1,-6,-6,-6,-1,-6,-1,-6,-6,1,-6]
private theorem k613_5 : ClosedSkeleton12 w613_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w613_6 : List Int := [-6,-1,6,6,6,-1,-6,-1,-6,-6,1,-6]
private theorem k613_6 : ClosedSkeleton12 w613_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w613_7 : List Int := [6,-1,-1,-1,6,1,-6,-1,-6,-6,1,-6]
private theorem k613_7 : ClosedSkeleton12 w613_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w613_8 : List Int := [6,1,1,1,6,1,-6,-1,-6,-6,1,-6]
private theorem k613_8 : ClosedSkeleton12 w613_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w613_9 : List Int := [-6,-1,-1,6,-1,-6,-6,-1,-6,-6,1,-6]
private theorem k613_9 : ClosedSkeleton12 w613_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w613_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w613_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w613_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w613_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w613_9 28 (by decide +kernel))
private def w613_10 : List Int := [-6,-1,-1,6,1,-6,-6,-1,-6,-6,1,-6]
private theorem k613_10 : ClosedSkeleton12 w613_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w613_11 : List Int := [6,1,-6,-1,-6,-6,-6,-1,-6,-6,1,-6]
private theorem k613_11 : ClosedSkeleton12 w613_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w613_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w613_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w613_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w613_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w613_11 28 (by decide +kernel))
private def w613_12 : List Int := [6,6,1,-6,-6,-6,-6,-1,-6,-6,1,-6]
private theorem k613_12 : ClosedSkeleton12 w613_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket613 : List (List Int) := [w613_0,w613_1,w613_2,w613_3,w613_4,w613_5,w613_6,w613_7,w613_8,w613_9,w613_10,w613_11,w613_12]
private theorem cov613 : dfaShardWords suffix613 6 = bucket613 := by decide +kernel
theorem close613 (v : List Int) (hv : v ∈ dfaShardWords suffix613 6) : ClosedSkeleton12 v := by
  rw [cov613] at hv
  simp only [bucket613,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k613_0
  · exact hv.symm ▸ k613_1
  · exact hv.symm ▸ k613_2
  · exact hv.symm ▸ k613_3
  · exact hv.symm ▸ k613_4
  · exact hv.symm ▸ k613_5
  · exact hv.symm ▸ k613_6
  · exact hv.symm ▸ k613_7
  · exact hv.symm ▸ k613_8
  · exact hv.symm ▸ k613_9
  · exact hv.symm ▸ k613_10
  · exact hv.symm ▸ k613_11
  · exact hv.symm ▸ k613_12
#print axioms close613
end AK3.Cost13.Batch
