import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix910 : List Int := [-6,-1,6,-1,6,6]
private def w910_0 : List Int := [6,-1,-1,6,-1,-1,-6,-1,6,-1,6,6]
private theorem k910_0 : ClosedSkeleton12 w910_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w910_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w910_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w910_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w910_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w910_0 28 (by decide +kernel))
private def w910_1 : List Int := [1,-6,-1,-1,-6,-1,-6,-1,6,-1,6,6]
private theorem k910_1 : ClosedSkeleton12 w910_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w910_2 : List Int := [1,-6,1,1,-6,-1,-6,-1,6,-1,6,6]
private theorem k910_2 : ClosedSkeleton12 w910_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w910_3 : List Int := [-6,-1,6,-1,6,-1,-6,-1,6,-1,6,6]
private theorem k910_3 : ClosedSkeleton12 w910_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w910_4 : List Int := [1,6,6,6,6,-1,-6,-1,6,-1,6,6]
private theorem k910_4 : ClosedSkeleton12 w910_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w910_5 : List Int := [-1,-1,-6,-6,1,1,-6,-1,6,-1,6,6]
private theorem k910_5 : ClosedSkeleton12 w910_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w910_6 : List Int := [-6,1,-6,1,-6,1,-6,-1,6,-1,6,6]
private theorem k910_6 : ClosedSkeleton12 w910_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w910_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w910_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w910_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w910_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w910_6 28 (by decide +kernel))
private def w910_7 : List Int := [-6,-6,1,-6,-6,1,-6,-1,6,-1,6,6]
private theorem k910_7 : ClosedSkeleton12 w910_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w910_8 : List Int := [6,-1,-6,-1,6,1,-6,-1,6,-1,6,6]
private theorem k910_8 : ClosedSkeleton12 w910_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w910_9 : List Int := [6,-1,6,-1,6,1,-6,-1,6,-1,6,6]
private theorem k910_9 : ClosedSkeleton12 w910_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w910_10 : List Int := [-1,-6,-1,-6,-1,-6,-6,-1,6,-1,6,6]
private theorem k910_10 : ClosedSkeleton12 w910_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w910_11 : List Int := [-6,1,6,6,-1,-6,-6,-1,6,-1,6,6]
private theorem k910_11 : ClosedSkeleton12 w910_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w910_12 : List Int := [1,6,1,6,1,-6,-6,-1,6,-1,6,6]
private theorem k910_12 : ClosedSkeleton12 w910_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w910_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w910_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w910_12 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w910_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w910_12 28 (by decide +kernel))
private def w910_13 : List Int := [6,1,6,6,1,-6,-6,-1,6,-1,6,6]
private theorem k910_13 : ClosedSkeleton12 w910_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w910_14 : List Int := [-1,-6,-6,-1,-6,-6,-6,-1,6,-1,6,6]
private theorem k910_14 : ClosedSkeleton12 w910_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket910 : List (List Int) := [w910_0,w910_1,w910_2,w910_3,w910_4,w910_5,w910_6,w910_7,w910_8,w910_9,w910_10,w910_11,w910_12,w910_13,w910_14]
private theorem cov910 : dfaShardWords suffix910 6 = bucket910 := by decide +kernel
theorem close910 (v : List Int) (hv : v ∈ dfaShardWords suffix910 6) : ClosedSkeleton12 v := by
  rw [cov910] at hv
  simp only [bucket910,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k910_0
  · exact hv.symm ▸ k910_1
  · exact hv.symm ▸ k910_2
  · exact hv.symm ▸ k910_3
  · exact hv.symm ▸ k910_4
  · exact hv.symm ▸ k910_5
  · exact hv.symm ▸ k910_6
  · exact hv.symm ▸ k910_7
  · exact hv.symm ▸ k910_8
  · exact hv.symm ▸ k910_9
  · exact hv.symm ▸ k910_10
  · exact hv.symm ▸ k910_11
  · exact hv.symm ▸ k910_12
  · exact hv.symm ▸ k910_13
  · exact hv.symm ▸ k910_14
#print axioms close910
end AK3.Cost13.Batch
