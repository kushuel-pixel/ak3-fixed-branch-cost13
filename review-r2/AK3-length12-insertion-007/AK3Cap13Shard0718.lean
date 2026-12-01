import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix718 : List Int := [1,6,1,-6,-6,-6]
private def w718_0 : List Int := [-1,-1,-6,1,1,1,1,6,1,-6,-6,-6]
private theorem k718_0 : ClosedSkeleton12 w718_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w718_1 : List Int := [1,1,1,1,-6,1,1,6,1,-6,-6,-6]
private theorem k718_1 : ClosedSkeleton12 w718_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w718_2 : List Int := [-1,-6,-6,-6,-1,-6,1,6,1,-6,-6,-6]
private theorem k718_2 : ClosedSkeleton12 w718_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w718_3 : List Int := [6,6,-1,6,-1,-6,1,6,1,-6,-6,-6]
private theorem k718_3 : ClosedSkeleton12 w718_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w718_4 : List Int := [-1,6,6,6,-1,-6,1,6,1,-6,-6,-6]
private theorem k718_4 : ClosedSkeleton12 w718_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w718_5 : List Int := [-6,-1,6,1,1,-6,1,6,1,-6,-6,-6]
private theorem k718_5 : ClosedSkeleton12 w718_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w718_6 : List Int := [1,-6,-1,-6,-6,-6,1,6,1,-6,-6,-6]
private theorem k718_6 : ClosedSkeleton12 w718_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w718_7 : List Int := [1,-6,1,-6,-6,-6,1,6,1,-6,-6,-6]
private theorem k718_7 : ClosedSkeleton12 w718_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w718_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w718_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w718_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w718_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w718_7 28 (by decide +kernel))
private def w718_8 : List Int := [1,6,-1,-1,-1,6,1,6,1,-6,-6,-6]
private theorem k718_8 : ClosedSkeleton12 w718_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w718_9 : List Int := [-6,-6,1,6,-1,6,1,6,1,-6,-6,-6]
private theorem k718_9 : ClosedSkeleton12 w718_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w718_10 : List Int := [1,6,1,1,1,6,1,6,1,-6,-6,-6]
private theorem k718_10 : ClosedSkeleton12 w718_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w718_11 : List Int := [6,1,6,1,1,6,1,6,1,-6,-6,-6]
private theorem k718_11 : ClosedSkeleton12 w718_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w718_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w718_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w718_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w718_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w718_11 28 (by decide +kernel))
private def w718_12 : List Int := [-6,-6,-6,1,6,6,1,6,1,-6,-6,-6]
private theorem k718_12 : ClosedSkeleton12 w718_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w718_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w718_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w718_12 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w718_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w718_12 28 (by decide +kernel))
private def w718_13 : List Int := [6,6,6,1,6,6,1,6,1,-6,-6,-6]
private theorem k718_13 : ClosedSkeleton12 w718_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w718_14 : List Int := [1,-6,-1,6,6,6,1,6,1,-6,-6,-6]
private theorem k718_14 : ClosedSkeleton12 w718_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w718_15 : List Int := [1,-6,1,6,6,6,1,6,1,-6,-6,-6]
private theorem k718_15 : ClosedSkeleton12 w718_15 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket718 : List (List Int) := [w718_0,w718_1,w718_2,w718_3,w718_4,w718_5,w718_6,w718_7,w718_8,w718_9,w718_10,w718_11,w718_12,w718_13,w718_14,w718_15]
private theorem cov718 : dfaShardWords suffix718 6 = bucket718 := by decide +kernel
theorem close718 (v : List Int) (hv : v ∈ dfaShardWords suffix718 6) : ClosedSkeleton12 v := by
  rw [cov718] at hv
  simp only [bucket718,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k718_0
  · exact hv.symm ▸ k718_1
  · exact hv.symm ▸ k718_2
  · exact hv.symm ▸ k718_3
  · exact hv.symm ▸ k718_4
  · exact hv.symm ▸ k718_5
  · exact hv.symm ▸ k718_6
  · exact hv.symm ▸ k718_7
  · exact hv.symm ▸ k718_8
  · exact hv.symm ▸ k718_9
  · exact hv.symm ▸ k718_10
  · exact hv.symm ▸ k718_11
  · exact hv.symm ▸ k718_12
  · exact hv.symm ▸ k718_13
  · exact hv.symm ▸ k718_14
  · exact hv.symm ▸ k718_15
#print axioms close718
end AK3.Cost13.Batch
