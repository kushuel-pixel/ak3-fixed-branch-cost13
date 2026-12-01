import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix60 : List Int := [-1,6,-1,6,-1,-1]
private def w60_0 : List Int := [1,-6,-1,-6,-1,-1,-1,6,-1,6,-1,-1]
private theorem k60_0 : ClosedSkeleton12 w60_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w60_1 : List Int := [1,-6,1,-6,-1,-1,-1,6,-1,6,-1,-1]
private theorem k60_1 : ClosedSkeleton12 w60_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w60_2 : List Int := [-1,-6,-6,-1,6,-1,-1,6,-1,6,-1,-1]
private theorem k60_2 : ClosedSkeleton12 w60_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w60_3 : List Int := [-6,1,-6,-1,-1,-6,-1,6,-1,6,-1,-1]
private theorem k60_3 : ClosedSkeleton12 w60_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w60_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w60_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w60_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w60_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w60_3 28 (by decide +kernel))
private def w60_4 : List Int := [6,6,1,-6,1,-6,-1,6,-1,6,-1,-1]
private theorem k60_4 : ClosedSkeleton12 w60_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w60_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w60_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w60_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w60_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w60_4 28 (by decide +kernel))
private def w60_5 : List Int := [1,6,1,-6,-6,-6,-1,6,-1,6,-1,-1]
private theorem k60_5 : ClosedSkeleton12 w60_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w60_6 : List Int := [-6,-6,-1,-6,-1,6,-1,6,-1,6,-1,-1]
private theorem k60_6 : ClosedSkeleton12 w60_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w60_7 : List Int := [-6,-6,-1,6,-1,6,-1,6,-1,6,-1,-1]
private theorem k60_7 : ClosedSkeleton12 w60_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w60_8 : List Int := [6,-1,-6,1,1,6,-1,6,-1,6,-1,-1]
private theorem k60_8 : ClosedSkeleton12 w60_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w60_9 : List Int := [6,-1,6,1,1,6,-1,6,-1,6,-1,-1]
private theorem k60_9 : ClosedSkeleton12 w60_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w60_10 : List Int := [-1,-1,-1,6,1,6,-1,6,-1,6,-1,-1]
private theorem k60_10 : ClosedSkeleton12 w60_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w60_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w60_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w60_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w60_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w60_10 28 (by decide +kernel))
private def w60_11 : List Int := [1,1,1,6,1,6,-1,6,-1,6,-1,-1]
private theorem k60_11 : ClosedSkeleton12 w60_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w60_12 : List Int := [1,6,1,6,6,6,-1,6,-1,6,-1,-1]
private theorem k60_12 : ClosedSkeleton12 w60_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w60_13 : List Int := [6,1,6,6,6,6,-1,6,-1,6,-1,-1]
private theorem k60_13 : ClosedSkeleton12 w60_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket60 : List (List Int) := [w60_0,w60_1,w60_2,w60_3,w60_4,w60_5,w60_6,w60_7,w60_8,w60_9,w60_10,w60_11,w60_12,w60_13]
private theorem cov60 : dfaShardWords suffix60 6 = bucket60 := by decide +kernel
theorem close60 (v : List Int) (hv : v ∈ dfaShardWords suffix60 6) : ClosedSkeleton12 v := by
  rw [cov60] at hv
  simp only [bucket60,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k60_0
  · exact hv.symm ▸ k60_1
  · exact hv.symm ▸ k60_2
  · exact hv.symm ▸ k60_3
  · exact hv.symm ▸ k60_4
  · exact hv.symm ▸ k60_5
  · exact hv.symm ▸ k60_6
  · exact hv.symm ▸ k60_7
  · exact hv.symm ▸ k60_8
  · exact hv.symm ▸ k60_9
  · exact hv.symm ▸ k60_10
  · exact hv.symm ▸ k60_11
  · exact hv.symm ▸ k60_12
  · exact hv.symm ▸ k60_13
#print axioms close60
end AK3.Cost13.Batch
