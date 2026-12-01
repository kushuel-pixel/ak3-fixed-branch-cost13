import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix216 : List Int := [-1,-1,-1,6,6,-1]
private def w216_0 : List Int := [-6,-6,-1,-6,-1,-1,-1,-1,-1,6,6,-1]
private theorem k216_0 : ClosedSkeleton12 w216_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w216_1 : List Int := [-6,-6,-1,6,-1,-1,-1,-1,-1,6,6,-1]
private theorem k216_1 : ClosedSkeleton12 w216_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w216_2 : List Int := [-1,-1,6,1,-6,-1,-1,-1,-1,6,6,-1]
private theorem k216_2 : ClosedSkeleton12 w216_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w216_3 : List Int := [6,1,-6,-6,-6,-1,-1,-1,-1,6,6,-1]
private theorem k216_3 : ClosedSkeleton12 w216_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w216_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w216_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w216_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w216_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w216_3 28 (by decide +kernel))
private def w216_4 : List Int := [1,6,1,6,6,-1,-1,-1,-1,6,6,-1]
private theorem k216_4 : ClosedSkeleton12 w216_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w216_5 : List Int := [6,1,6,6,6,-1,-1,-1,-1,6,6,-1]
private theorem k216_5 : ClosedSkeleton12 w216_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w216_6 : List Int := [6,6,-1,-1,-1,-6,-1,-1,-1,6,6,-1]
private theorem k216_6 : ClosedSkeleton12 w216_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w216_7 : List Int := [-1,6,6,-1,-1,-6,-1,-1,-1,6,6,-1]
private theorem k216_7 : ClosedSkeleton12 w216_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w216_8 : List Int := [6,6,1,1,1,-6,-1,-1,-1,6,6,-1]
private theorem k216_8 : ClosedSkeleton12 w216_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w216_9 : List Int := [1,1,6,6,1,-6,-1,-1,-1,6,6,-1]
private theorem k216_9 : ClosedSkeleton12 w216_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w216_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w216_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w216_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w216_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w216_9 28 (by decide +kernel))
private def w216_10 : List Int := [-6,-1,6,1,-6,-6,-1,-1,-1,6,6,-1]
private theorem k216_10 : ClosedSkeleton12 w216_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w216_11 : List Int := [-6,1,1,6,1,6,-1,-1,-1,6,6,-1]
private theorem k216_11 : ClosedSkeleton12 w216_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w216_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w216_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w216_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w216_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w216_11 28 (by decide +kernel))
private def w216_12 : List Int := [-1,-6,-1,-1,6,6,-1,-1,-1,6,6,-1]
private theorem k216_12 : ClosedSkeleton12 w216_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket216 : List (List Int) := [w216_0,w216_1,w216_2,w216_3,w216_4,w216_5,w216_6,w216_7,w216_8,w216_9,w216_10,w216_11,w216_12]
private theorem cov216 : dfaShardWords suffix216 6 = bucket216 := by decide +kernel
theorem close216 (v : List Int) (hv : v ∈ dfaShardWords suffix216 6) : ClosedSkeleton12 v := by
  rw [cov216] at hv
  simp only [bucket216,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k216_0
  · exact hv.symm ▸ k216_1
  · exact hv.symm ▸ k216_2
  · exact hv.symm ▸ k216_3
  · exact hv.symm ▸ k216_4
  · exact hv.symm ▸ k216_5
  · exact hv.symm ▸ k216_6
  · exact hv.symm ▸ k216_7
  · exact hv.symm ▸ k216_8
  · exact hv.symm ▸ k216_9
  · exact hv.symm ▸ k216_10
  · exact hv.symm ▸ k216_11
  · exact hv.symm ▸ k216_12
#print axioms close216
end AK3.Cost13.Batch
