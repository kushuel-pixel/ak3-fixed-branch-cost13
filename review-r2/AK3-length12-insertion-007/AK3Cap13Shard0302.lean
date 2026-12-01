import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix302 : List Int := [-6,-6,-1,6,1,1]
private def w302_0 : List Int := [6,-1,-6,-1,-6,-1,-6,-6,-1,6,1,1]
private theorem k302_0 : ClosedSkeleton12 w302_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w302_1 : List Int := [6,-1,6,-1,-6,-1,-6,-6,-1,6,1,1]
private theorem k302_1 : ClosedSkeleton12 w302_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w302_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w302_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w302_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w302_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w302_1 28 (by decide +kernel))
private def w302_2 : List Int := [1,6,-1,-1,6,-1,-6,-6,-1,6,1,1]
private theorem k302_2 : ClosedSkeleton12 w302_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w302_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w302_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w302_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w302_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w302_2 28 (by decide +kernel))
private def w302_3 : List Int := [-6,-6,1,6,6,-1,-6,-6,-1,6,1,1]
private theorem k302_3 : ClosedSkeleton12 w302_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w302_4 : List Int := [6,-1,-1,-6,1,1,-6,-6,-1,6,1,1]
private theorem k302_4 : ClosedSkeleton12 w302_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w302_5 : List Int := [-6,-1,-6,-1,-6,1,-6,-6,-1,6,1,1]
private theorem k302_5 : ClosedSkeleton12 w302_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w302_6 : List Int := [-1,6,1,1,-6,1,-6,-6,-1,6,1,1]
private theorem k302_6 : ClosedSkeleton12 w302_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w302_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w302_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w302_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w302_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w302_6 28 (by decide +kernel))
private def w302_7 : List Int := [1,6,1,1,6,1,-6,-6,-1,6,1,1]
private theorem k302_7 : ClosedSkeleton12 w302_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w302_8 : List Int := [6,1,6,1,6,1,-6,-6,-1,6,1,1]
private theorem k302_8 : ClosedSkeleton12 w302_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w302_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w302_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w302_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w302_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w302_8 28 (by decide +kernel))
private def w302_9 : List Int := [-6,1,1,1,1,-6,-6,-6,-1,6,1,1]
private theorem k302_9 : ClosedSkeleton12 w302_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w302_10 : List Int := [1,1,-6,1,1,-6,-6,-6,-1,6,1,1]
private theorem k302_10 : ClosedSkeleton12 w302_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket302 : List (List Int) := [w302_0,w302_1,w302_2,w302_3,w302_4,w302_5,w302_6,w302_7,w302_8,w302_9,w302_10]
private theorem cov302 : dfaShardWords suffix302 6 = bucket302 := by decide +kernel
theorem close302 (v : List Int) (hv : v ∈ dfaShardWords suffix302 6) : ClosedSkeleton12 v := by
  rw [cov302] at hv
  simp only [bucket302,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k302_0
  · exact hv.symm ▸ k302_1
  · exact hv.symm ▸ k302_2
  · exact hv.symm ▸ k302_3
  · exact hv.symm ▸ k302_4
  · exact hv.symm ▸ k302_5
  · exact hv.symm ▸ k302_6
  · exact hv.symm ▸ k302_7
  · exact hv.symm ▸ k302_8
  · exact hv.symm ▸ k302_9
  · exact hv.symm ▸ k302_10
#print axioms close302
end AK3.Cost13.Batch
