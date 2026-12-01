import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix318 : List Int := [1,1,6,6,1,1]
private def w318_0 : List Int := [-6,-6,-1,-6,1,1,1,1,6,6,1,1]
private theorem k318_0 : ClosedSkeleton12 w318_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w318_1 : List Int := [-6,-6,-1,6,1,1,1,1,6,6,1,1]
private theorem k318_1 : ClosedSkeleton12 w318_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w318_2 : List Int := [-6,-1,-1,-1,-6,1,1,1,6,6,1,1]
private theorem k318_2 : ClosedSkeleton12 w318_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w318_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w318_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w318_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w318_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w318_2 28 (by decide +kernel))
private def w318_3 : List Int := [-6,1,1,1,-6,1,1,1,6,6,1,1]
private theorem k318_3 : ClosedSkeleton12 w318_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w318_4 : List Int := [1,1,-6,1,-6,1,1,1,6,6,1,1]
private theorem k318_4 : ClosedSkeleton12 w318_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w318_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w318_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w318_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w318_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w318_4 28 (by decide +kernel))
private def w318_5 : List Int := [-1,-6,1,6,6,1,1,1,6,6,1,1]
private theorem k318_5 : ClosedSkeleton12 w318_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w318_6 : List Int := [1,-6,-6,-1,-1,-6,1,1,6,6,1,1]
private theorem k318_6 : ClosedSkeleton12 w318_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w318_7 : List Int := [-1,-1,-6,-6,1,-6,1,1,6,6,1,1]
private theorem k318_7 : ClosedSkeleton12 w318_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w318_8 : List Int := [-6,1,-6,1,-6,-6,1,1,6,6,1,1]
private theorem k318_8 : ClosedSkeleton12 w318_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w318_9 : List Int := [-6,-6,1,-6,-6,-6,1,1,6,6,1,1]
private theorem k318_9 : ClosedSkeleton12 w318_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w318_10 : List Int := [-6,-1,-1,-6,1,6,1,1,6,6,1,1]
private theorem k318_10 : ClosedSkeleton12 w318_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w318_11 : List Int := [1,6,-1,-1,6,6,1,1,6,6,1,1]
private theorem k318_11 : ClosedSkeleton12 w318_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w318_12 : List Int := [-6,-6,1,6,6,6,1,1,6,6,1,1]
private theorem k318_12 : ClosedSkeleton12 w318_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket318 : List (List Int) := [w318_0,w318_1,w318_2,w318_3,w318_4,w318_5,w318_6,w318_7,w318_8,w318_9,w318_10,w318_11,w318_12]
private theorem cov318 : dfaShardWords suffix318 6 = bucket318 := by decide +kernel
theorem close318 (v : List Int) (hv : v ∈ dfaShardWords suffix318 6) : ClosedSkeleton12 v := by
  rw [cov318] at hv
  simp only [bucket318,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k318_0
  · exact hv.symm ▸ k318_1
  · exact hv.symm ▸ k318_2
  · exact hv.symm ▸ k318_3
  · exact hv.symm ▸ k318_4
  · exact hv.symm ▸ k318_5
  · exact hv.symm ▸ k318_6
  · exact hv.symm ▸ k318_7
  · exact hv.symm ▸ k318_8
  · exact hv.symm ▸ k318_9
  · exact hv.symm ▸ k318_10
  · exact hv.symm ▸ k318_11
  · exact hv.symm ▸ k318_12
#print axioms close318
end AK3.Cost13.Batch
