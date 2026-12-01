import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix257 : List Int := [6,1,-6,1,1,1]
private def w257_0 : List Int := [6,-1,-1,-6,-1,-1,6,1,-6,1,1,1]
private theorem k257_0 : ClosedSkeleton12 w257_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w257_1 : List Int := [-1,-6,1,1,-6,-1,6,1,-6,1,1,1]
private theorem k257_1 : ClosedSkeleton12 w257_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w257_2 : List Int := [-6,1,6,-1,6,-1,6,1,-6,1,1,1]
private theorem k257_2 : ClosedSkeleton12 w257_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w257_3 : List Int := [-6,1,6,1,6,-1,6,1,-6,1,1,1]
private theorem k257_3 : ClosedSkeleton12 w257_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w257_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w257_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w257_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w257_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w257_3 28 (by decide +kernel))
private def w257_4 : List Int := [6,6,1,6,6,-1,6,1,-6,1,1,1]
private theorem k257_4 : ClosedSkeleton12 w257_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w257_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w257_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w257_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w257_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w257_4 28 (by decide +kernel))
private def w257_5 : List Int := [-6,-1,-1,-6,1,1,6,1,-6,1,1,1]
private theorem k257_5 : ClosedSkeleton12 w257_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w257_6 : List Int := [6,-1,-6,-1,-6,1,6,1,-6,1,1,1]
private theorem k257_6 : ClosedSkeleton12 w257_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w257_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w257_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w257_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w257_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w257_6 28 (by decide +kernel))
private def w257_7 : List Int := [6,-1,6,-1,-6,1,6,1,-6,1,1,1]
private theorem k257_7 : ClosedSkeleton12 w257_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w257_8 : List Int := [1,6,-1,-1,6,1,6,1,-6,1,1,1]
private theorem k257_8 : ClosedSkeleton12 w257_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w257_9 : List Int := [-6,-6,1,6,6,1,6,1,-6,1,1,1]
private theorem k257_9 : ClosedSkeleton12 w257_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w257_10 : List Int := [1,-6,-1,-6,-1,6,6,1,-6,1,1,1]
private theorem k257_10 : ClosedSkeleton12 w257_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w257_11 : List Int := [1,-6,1,-6,-1,6,6,1,-6,1,1,1]
private theorem k257_11 : ClosedSkeleton12 w257_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w257_12 : List Int := [-1,-1,6,1,1,6,6,1,-6,1,1,1]
private theorem k257_12 : ClosedSkeleton12 w257_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w257_13 : List Int := [6,1,-6,-6,1,6,6,1,-6,1,1,1]
private theorem k257_13 : ClosedSkeleton12 w257_13 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w257_13 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w257_13 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w257_13 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w257_13 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w257_13 28 (by decide +kernel))
private def w257_14 : List Int := [-1,-6,-6,-1,6,6,6,1,-6,1,1,1]
private theorem k257_14 : ClosedSkeleton12 w257_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket257 : List (List Int) := [w257_0,w257_1,w257_2,w257_3,w257_4,w257_5,w257_6,w257_7,w257_8,w257_9,w257_10,w257_11,w257_12,w257_13,w257_14]
private theorem cov257 : dfaShardWords suffix257 6 = bucket257 := by decide +kernel
theorem close257 (v : List Int) (hv : v ∈ dfaShardWords suffix257 6) : ClosedSkeleton12 v := by
  rw [cov257] at hv
  simp only [bucket257,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k257_0
  · exact hv.symm ▸ k257_1
  · exact hv.symm ▸ k257_2
  · exact hv.symm ▸ k257_3
  · exact hv.symm ▸ k257_4
  · exact hv.symm ▸ k257_5
  · exact hv.symm ▸ k257_6
  · exact hv.symm ▸ k257_7
  · exact hv.symm ▸ k257_8
  · exact hv.symm ▸ k257_9
  · exact hv.symm ▸ k257_10
  · exact hv.symm ▸ k257_11
  · exact hv.symm ▸ k257_12
  · exact hv.symm ▸ k257_13
  · exact hv.symm ▸ k257_14
#print axioms close257
end AK3.Cost13.Batch
