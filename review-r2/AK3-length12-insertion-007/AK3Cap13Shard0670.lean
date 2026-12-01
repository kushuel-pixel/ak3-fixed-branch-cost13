import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix670 : List Int := [-6,1,6,-1,-6,-6]
private def w670_0 : List Int := [-6,-6,-1,-1,-1,-1,-6,1,6,-1,-6,-6]
private theorem k670_0 : ClosedSkeleton12 w670_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w670_1 : List Int := [-1,-6,-1,-1,-6,-1,-6,1,6,-1,-6,-6]
private theorem k670_1 : ClosedSkeleton12 w670_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w670_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w670_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w670_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w670_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w670_1 28 (by decide +kernel))
private def w670_2 : List Int := [-1,-1,-1,-6,-6,-1,-6,1,6,-1,-6,-6]
private theorem k670_2 : ClosedSkeleton12 w670_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w670_3 : List Int := [1,1,1,-6,-6,-1,-6,1,6,-1,-6,-6]
private theorem k670_3 : ClosedSkeleton12 w670_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w670_4 : List Int := [-6,-1,6,1,6,-1,-6,1,6,-1,-6,-6]
private theorem k670_4 : ClosedSkeleton12 w670_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w670_5 : List Int := [6,6,6,6,1,1,-6,1,6,-1,-6,-6]
private theorem k670_5 : ClosedSkeleton12 w670_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w670_6 : List Int := [1,6,-1,-1,-6,1,-6,1,6,-1,-6,-6]
private theorem k670_6 : ClosedSkeleton12 w670_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w670_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w670_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w670_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w670_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w670_6 28 (by decide +kernel))
private def w670_7 : List Int := [-6,1,-6,1,6,1,-6,1,6,-1,-6,-6]
private theorem k670_7 : ClosedSkeleton12 w670_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w670_8 : List Int := [6,-1,-1,-1,-1,-6,-6,1,6,-1,-6,-6]
private theorem k670_8 : ClosedSkeleton12 w670_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w670_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w670_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w670_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w670_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w670_8 28 (by decide +kernel))
private def w670_9 : List Int := [-1,-6,1,-6,-1,-6,-6,1,6,-1,-6,-6]
private theorem k670_9 : ClosedSkeleton12 w670_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w670_10 : List Int := [1,6,1,-6,1,-6,-6,1,6,-1,-6,-6]
private theorem k670_10 : ClosedSkeleton12 w670_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w670_11 : List Int := [-6,-6,1,1,-6,-6,-6,1,6,-1,-6,-6]
private theorem k670_11 : ClosedSkeleton12 w670_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w670_12 : List Int := [6,1,1,-6,-6,-6,-6,1,6,-1,-6,-6]
private theorem k670_12 : ClosedSkeleton12 w670_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w670_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w670_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w670_12 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w670_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w670_12 28 (by decide +kernel))
def bucket670 : List (List Int) := [w670_0,w670_1,w670_2,w670_3,w670_4,w670_5,w670_6,w670_7,w670_8,w670_9,w670_10,w670_11,w670_12]
private theorem cov670 : dfaShardWords suffix670 6 = bucket670 := by decide +kernel
theorem close670 (v : List Int) (hv : v ∈ dfaShardWords suffix670 6) : ClosedSkeleton12 v := by
  rw [cov670] at hv
  simp only [bucket670,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k670_0
  · exact hv.symm ▸ k670_1
  · exact hv.symm ▸ k670_2
  · exact hv.symm ▸ k670_3
  · exact hv.symm ▸ k670_4
  · exact hv.symm ▸ k670_5
  · exact hv.symm ▸ k670_6
  · exact hv.symm ▸ k670_7
  · exact hv.symm ▸ k670_8
  · exact hv.symm ▸ k670_9
  · exact hv.symm ▸ k670_10
  · exact hv.symm ▸ k670_11
  · exact hv.symm ▸ k670_12
#print axioms close670
end AK3.Cost13.Batch
