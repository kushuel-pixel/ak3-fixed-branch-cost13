import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix324 : List Int := [-1,-1,-1,-1,-6,1]
private def w324_0 : List Int := [1,-6,-1,-6,-1,-1,-1,-1,-1,-1,-6,1]
private theorem k324_0 : ClosedSkeleton12 w324_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w324_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w324_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w324_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w324_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w324_0 28 (by decide +kernel))
private def w324_1 : List Int := [1,-6,1,-6,-1,-1,-1,-1,-1,-1,-6,1]
private theorem k324_1 : ClosedSkeleton12 w324_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w324_2 : List Int := [-1,-6,-6,-1,6,-1,-1,-1,-1,-1,-6,1]
private theorem k324_2 : ClosedSkeleton12 w324_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w324_3 : List Int := [-6,1,-6,-1,-1,-6,-1,-1,-1,-1,-6,1]
private theorem k324_3 : ClosedSkeleton12 w324_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w324_4 : List Int := [6,6,1,-6,1,-6,-1,-1,-1,-1,-6,1]
private theorem k324_4 : ClosedSkeleton12 w324_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w324_5 : List Int := [1,6,1,-6,-6,-6,-1,-1,-1,-1,-6,1]
private theorem k324_5 : ClosedSkeleton12 w324_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w324_6 : List Int := [-6,-6,-1,-6,-1,6,-1,-1,-1,-1,-6,1]
private theorem k324_6 : ClosedSkeleton12 w324_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w324_7 : List Int := [-6,-6,-1,6,-1,6,-1,-1,-1,-1,-6,1]
private theorem k324_7 : ClosedSkeleton12 w324_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w324_8 : List Int := [6,-1,-6,1,1,6,-1,-1,-1,-1,-6,1]
private theorem k324_8 : ClosedSkeleton12 w324_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w324_9 : List Int := [6,-1,6,1,1,6,-1,-1,-1,-1,-6,1]
private theorem k324_9 : ClosedSkeleton12 w324_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w324_10 : List Int := [-1,-1,-1,6,1,6,-1,-1,-1,-1,-6,1]
private theorem k324_10 : ClosedSkeleton12 w324_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w324_11 : List Int := [1,1,1,6,1,6,-1,-1,-1,-1,-6,1]
private theorem k324_11 : ClosedSkeleton12 w324_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w324_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w324_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w324_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w324_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w324_11 28 (by decide +kernel))
private def w324_12 : List Int := [1,6,1,6,6,6,-1,-1,-1,-1,-6,1]
private theorem k324_12 : ClosedSkeleton12 w324_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w324_13 : List Int := [6,1,6,6,6,6,-1,-1,-1,-1,-6,1]
private theorem k324_13 : ClosedSkeleton12 w324_13 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w324_13 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w324_13 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w324_13 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w324_13 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w324_13 28 (by decide +kernel))
def bucket324 : List (List Int) := [w324_0,w324_1,w324_2,w324_3,w324_4,w324_5,w324_6,w324_7,w324_8,w324_9,w324_10,w324_11,w324_12,w324_13]
private theorem cov324 : dfaShardWords suffix324 6 = bucket324 := by decide +kernel
theorem close324 (v : List Int) (hv : v ∈ dfaShardWords suffix324 6) : ClosedSkeleton12 v := by
  rw [cov324] at hv
  simp only [bucket324,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k324_0
  · exact hv.symm ▸ k324_1
  · exact hv.symm ▸ k324_2
  · exact hv.symm ▸ k324_3
  · exact hv.symm ▸ k324_4
  · exact hv.symm ▸ k324_5
  · exact hv.symm ▸ k324_6
  · exact hv.symm ▸ k324_7
  · exact hv.symm ▸ k324_8
  · exact hv.symm ▸ k324_9
  · exact hv.symm ▸ k324_10
  · exact hv.symm ▸ k324_11
  · exact hv.symm ▸ k324_12
  · exact hv.symm ▸ k324_13
#print axioms close324
end AK3.Cost13.Batch
