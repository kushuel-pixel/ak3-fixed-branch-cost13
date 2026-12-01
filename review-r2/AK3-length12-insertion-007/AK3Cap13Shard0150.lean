import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix150 : List Int := [-1,6,1,-6,-6,-1]
private def w150_0 : List Int := [-6,1,1,-6,-1,-1,-1,6,1,-6,-6,-1]
private theorem k150_0 : ClosedSkeleton12 w150_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w150_1 : List Int := [1,1,-6,-6,-1,-1,-1,6,1,-6,-6,-1]
private theorem k150_1 : ClosedSkeleton12 w150_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w150_2 : List Int := [1,6,1,1,-6,-1,-1,6,1,-6,-6,-1]
private theorem k150_2 : ClosedSkeleton12 w150_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w150_3 : List Int := [6,1,6,1,-6,-1,-1,6,1,-6,-6,-1]
private theorem k150_3 : ClosedSkeleton12 w150_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w150_4 : List Int := [-6,1,-6,-1,6,-1,-1,6,1,-6,-6,-1]
private theorem k150_4 : ClosedSkeleton12 w150_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w150_5 : List Int := [6,1,-6,1,6,-1,-1,6,1,-6,-6,-1]
private theorem k150_5 : ClosedSkeleton12 w150_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w150_6 : List Int := [1,1,6,-1,-1,-6,-1,6,1,-6,-6,-1]
private theorem k150_6 : ClosedSkeleton12 w150_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w150_7 : List Int := [1,6,-1,-6,-1,-6,-1,6,1,-6,-6,-1]
private theorem k150_7 : ClosedSkeleton12 w150_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w150_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w150_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w150_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w150_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w150_7 28 (by decide +kernel))
private def w150_8 : List Int := [-6,-1,6,6,1,-6,-1,6,1,-6,-6,-1]
private theorem k150_8 : ClosedSkeleton12 w150_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w150_9 : List Int := [-1,-6,-6,1,-6,-6,-1,6,1,-6,-6,-1]
private theorem k150_9 : ClosedSkeleton12 w150_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w150_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w150_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w150_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w150_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w150_9 28 (by decide +kernel))
private def w150_10 : List Int := [1,1,6,-1,-1,6,-1,6,1,-6,-6,-1]
private theorem k150_10 : ClosedSkeleton12 w150_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w150_11 : List Int := [1,6,-1,-6,-1,6,-1,6,1,-6,-6,-1]
private theorem k150_11 : ClosedSkeleton12 w150_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w150_12 : List Int := [-6,-1,6,6,1,6,-1,6,1,-6,-6,-1]
private theorem k150_12 : ClosedSkeleton12 w150_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w150_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w150_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w150_12 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w150_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w150_12 28 (by decide +kernel))
private def w150_13 : List Int := [-1,-6,-6,1,6,6,-1,6,1,-6,-6,-1]
private theorem k150_13 : ClosedSkeleton12 w150_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket150 : List (List Int) := [w150_0,w150_1,w150_2,w150_3,w150_4,w150_5,w150_6,w150_7,w150_8,w150_9,w150_10,w150_11,w150_12,w150_13]
private theorem cov150 : dfaShardWords suffix150 6 = bucket150 := by decide +kernel
theorem close150 (v : List Int) (hv : v ∈ dfaShardWords suffix150 6) : ClosedSkeleton12 v := by
  rw [cov150] at hv
  simp only [bucket150,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k150_0
  · exact hv.symm ▸ k150_1
  · exact hv.symm ▸ k150_2
  · exact hv.symm ▸ k150_3
  · exact hv.symm ▸ k150_4
  · exact hv.symm ▸ k150_5
  · exact hv.symm ▸ k150_6
  · exact hv.symm ▸ k150_7
  · exact hv.symm ▸ k150_8
  · exact hv.symm ▸ k150_9
  · exact hv.symm ▸ k150_10
  · exact hv.symm ▸ k150_11
  · exact hv.symm ▸ k150_12
  · exact hv.symm ▸ k150_13
#print axioms close150
end AK3.Cost13.Batch
