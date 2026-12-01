import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix558 : List Int := [-1,-1,6,6,-1,-6]
private def w558_0 : List Int := [-1,-6,-6,-1,-1,-1,-1,-1,6,6,-1,-6]
private theorem k558_0 : ClosedSkeleton12 w558_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w558_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w558_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w558_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w558_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w558_0 28 (by decide +kernel))
private def w558_1 : List Int := [-1,6,-1,-1,-6,-1,-1,-1,6,6,-1,-6]
private theorem k558_1 : ClosedSkeleton12 w558_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w558_2 : List Int := [-6,-1,-6,1,-6,-1,-1,-1,6,6,-1,-6]
private theorem k558_2 : ClosedSkeleton12 w558_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w558_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w558_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w558_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w558_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w558_2 28 (by decide +kernel))
private def w558_3 : List Int := [-1,6,-1,-1,6,-1,-1,-1,6,6,-1,-6]
private theorem k558_3 : ClosedSkeleton12 w558_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w558_4 : List Int := [-6,-1,-6,1,6,-1,-1,-1,6,6,-1,-6]
private theorem k558_4 : ClosedSkeleton12 w558_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w558_5 : List Int := [-6,-1,-1,-1,-1,-6,-1,-1,6,6,-1,-6]
private theorem k558_5 : ClosedSkeleton12 w558_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w558_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w558_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w558_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w558_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w558_5 28 (by decide +kernel))
private def w558_6 : List Int := [-1,-1,-1,-1,-6,-6,-1,-1,6,6,-1,-6]
private theorem k558_6 : ClosedSkeleton12 w558_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w558_7 : List Int := [-1,-6,1,6,-1,6,-1,-1,6,6,-1,-6]
private theorem k558_7 : ClosedSkeleton12 w558_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w558_8 : List Int := [-6,-6,-6,1,1,6,-1,-1,6,6,-1,-6]
private theorem k558_8 : ClosedSkeleton12 w558_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w558_9 : List Int := [6,6,6,1,1,6,-1,-1,6,6,-1,-6]
private theorem k558_9 : ClosedSkeleton12 w558_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w558_10 : List Int := [1,-6,-1,6,1,6,-1,-1,6,6,-1,-6]
private theorem k558_10 : ClosedSkeleton12 w558_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w558_11 : List Int := [1,-6,1,6,1,6,-1,-1,6,6,-1,-6]
private theorem k558_11 : ClosedSkeleton12 w558_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w558_12 : List Int := [6,6,1,1,6,6,-1,-1,6,6,-1,-6]
private theorem k558_12 : ClosedSkeleton12 w558_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w558_13 : List Int := [1,1,6,6,6,6,-1,-1,6,6,-1,-6]
private theorem k558_13 : ClosedSkeleton12 w558_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket558 : List (List Int) := [w558_0,w558_1,w558_2,w558_3,w558_4,w558_5,w558_6,w558_7,w558_8,w558_9,w558_10,w558_11,w558_12,w558_13]
private theorem cov558 : dfaShardWords suffix558 6 = bucket558 := by decide +kernel
theorem close558 (v : List Int) (hv : v ∈ dfaShardWords suffix558 6) : ClosedSkeleton12 v := by
  rw [cov558] at hv
  simp only [bucket558,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k558_0
  · exact hv.symm ▸ k558_1
  · exact hv.symm ▸ k558_2
  · exact hv.symm ▸ k558_3
  · exact hv.symm ▸ k558_4
  · exact hv.symm ▸ k558_5
  · exact hv.symm ▸ k558_6
  · exact hv.symm ▸ k558_7
  · exact hv.symm ▸ k558_8
  · exact hv.symm ▸ k558_9
  · exact hv.symm ▸ k558_10
  · exact hv.symm ▸ k558_11
  · exact hv.symm ▸ k558_12
  · exact hv.symm ▸ k558_13
#print axioms close558
end AK3.Cost13.Batch
