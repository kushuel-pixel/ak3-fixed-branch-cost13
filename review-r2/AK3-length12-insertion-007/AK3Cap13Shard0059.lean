import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix59 : List Int := [-6,-6,-1,6,-1,-1]
private def w59_0 : List Int := [1,-6,-6,-1,-1,-1,-6,-6,-1,6,-1,-1]
private theorem k59_0 : ClosedSkeleton12 w59_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w59_1 : List Int := [-6,1,-6,1,-6,-1,-6,-6,-1,6,-1,-1]
private theorem k59_1 : ClosedSkeleton12 w59_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w59_2 : List Int := [-6,-6,1,-6,-6,-1,-6,-6,-1,6,-1,-1]
private theorem k59_2 : ClosedSkeleton12 w59_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w59_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w59_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w59_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w59_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w59_2 28 (by decide +kernel))
private def w59_3 : List Int := [6,-1,-6,-1,6,-1,-6,-6,-1,6,-1,-1]
private theorem k59_3 : ClosedSkeleton12 w59_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w59_4 : List Int := [6,-1,6,-1,6,-1,-6,-6,-1,6,-1,-1]
private theorem k59_4 : ClosedSkeleton12 w59_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w59_5 : List Int := [1,-6,-6,1,1,1,-6,-6,-1,6,-1,-1]
private theorem k59_5 : ClosedSkeleton12 w59_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w59_6 : List Int := [6,-1,-1,6,1,1,-6,-6,-1,6,-1,-1]
private theorem k59_6 : ClosedSkeleton12 w59_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w59_7 : List Int := [-6,1,-6,-1,-6,1,-6,-6,-1,6,-1,-1]
private theorem k59_7 : ClosedSkeleton12 w59_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w59_8 : List Int := [6,1,-6,1,-6,1,-6,-6,-1,6,-1,-1]
private theorem k59_8 : ClosedSkeleton12 w59_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w59_9 : List Int := [-6,-1,-6,-1,6,1,-6,-6,-1,6,-1,-1]
private theorem k59_9 : ClosedSkeleton12 w59_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w59_10 : List Int := [-1,6,1,1,6,1,-6,-6,-1,6,-1,-1]
private theorem k59_10 : ClosedSkeleton12 w59_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w59_11 : List Int := [-1,-1,-6,-1,-1,-6,-6,-6,-1,6,-1,-1]
private theorem k59_11 : ClosedSkeleton12 w59_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w59_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w59_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w59_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w59_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w59_11 28 (by decide +kernel))
private def w59_12 : List Int := [-1,-1,-6,1,1,-6,-6,-6,-1,6,-1,-1]
private theorem k59_12 : ClosedSkeleton12 w59_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w59_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w59_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w59_12 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w59_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w59_12 28 (by decide +kernel))
private def w59_13 : List Int := [1,1,1,1,-6,-6,-6,-6,-1,6,-1,-1]
private theorem k59_13 : ClosedSkeleton12 w59_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket59 : List (List Int) := [w59_0,w59_1,w59_2,w59_3,w59_4,w59_5,w59_6,w59_7,w59_8,w59_9,w59_10,w59_11,w59_12,w59_13]
private theorem cov59 : dfaShardWords suffix59 6 = bucket59 := by decide +kernel
theorem close59 (v : List Int) (hv : v ∈ dfaShardWords suffix59 6) : ClosedSkeleton12 v := by
  rw [cov59] at hv
  simp only [bucket59,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k59_0
  · exact hv.symm ▸ k59_1
  · exact hv.symm ▸ k59_2
  · exact hv.symm ▸ k59_3
  · exact hv.symm ▸ k59_4
  · exact hv.symm ▸ k59_5
  · exact hv.symm ▸ k59_6
  · exact hv.symm ▸ k59_7
  · exact hv.symm ▸ k59_8
  · exact hv.symm ▸ k59_9
  · exact hv.symm ▸ k59_10
  · exact hv.symm ▸ k59_11
  · exact hv.symm ▸ k59_12
  · exact hv.symm ▸ k59_13
#print axioms close59
end AK3.Cost13.Batch
