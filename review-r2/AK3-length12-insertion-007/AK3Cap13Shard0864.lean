import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix864 : List Int := [-1,-1,-1,6,1,6]
private def w864_0 : List Int := [-1,6,-1,-6,-1,-1,-1,-1,-1,6,1,6]
private theorem k864_0 : ClosedSkeleton12 w864_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w864_1 : List Int := [1,6,-1,6,-1,-1,-1,-1,-1,6,1,6]
private theorem k864_1 : ClosedSkeleton12 w864_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w864_2 : List Int := [-6,-6,-1,-1,-6,-1,-1,-1,-1,6,1,6]
private theorem k864_2 : ClosedSkeleton12 w864_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w864_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w864_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w864_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w864_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w864_2 28 (by decide +kernel))
private def w864_3 : List Int := [1,-6,-6,1,6,-1,-1,-1,-1,6,1,6]
private theorem k864_3 : ClosedSkeleton12 w864_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w864_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w864_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w864_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w864_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w864_3 28 (by decide +kernel))
private def w864_4 : List Int := [6,-1,-1,6,6,-1,-1,-1,-1,6,1,6]
private theorem k864_4 : ClosedSkeleton12 w864_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w864_5 : List Int := [-1,-1,-1,-6,1,-6,-1,-1,-1,6,1,6]
private theorem k864_5 : ClosedSkeleton12 w864_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w864_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w864_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w864_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w864_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w864_5 28 (by decide +kernel))
private def w864_6 : List Int := [1,1,1,-6,1,-6,-1,-1,-1,6,1,6]
private theorem k864_6 : ClosedSkeleton12 w864_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w864_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w864_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w864_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w864_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w864_6 28 (by decide +kernel))
private def w864_7 : List Int := [-6,1,-6,-6,-6,-6,-1,-1,-1,6,1,6]
private theorem k864_7 : ClosedSkeleton12 w864_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w864_8 : List Int := [-6,1,6,-1,-1,6,-1,-1,-1,6,1,6]
private theorem k864_8 : ClosedSkeleton12 w864_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w864_9 : List Int := [6,6,1,6,-1,6,-1,-1,-1,6,1,6]
private theorem k864_9 : ClosedSkeleton12 w864_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w864_10 : List Int := [-6,1,6,1,1,6,-1,-1,-1,6,1,6]
private theorem k864_10 : ClosedSkeleton12 w864_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w864_11 : List Int := [6,6,1,6,1,6,-1,-1,-1,6,1,6]
private theorem k864_11 : ClosedSkeleton12 w864_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w864_12 : List Int := [1,1,-6,-1,6,6,-1,-1,-1,6,1,6]
private theorem k864_12 : ClosedSkeleton12 w864_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket864 : List (List Int) := [w864_0,w864_1,w864_2,w864_3,w864_4,w864_5,w864_6,w864_7,w864_8,w864_9,w864_10,w864_11,w864_12]
private theorem cov864 : dfaShardWords suffix864 6 = bucket864 := by decide +kernel
theorem close864 (v : List Int) (hv : v ∈ dfaShardWords suffix864 6) : ClosedSkeleton12 v := by
  rw [cov864] at hv
  simp only [bucket864,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k864_0
  · exact hv.symm ▸ k864_1
  · exact hv.symm ▸ k864_2
  · exact hv.symm ▸ k864_3
  · exact hv.symm ▸ k864_4
  · exact hv.symm ▸ k864_5
  · exact hv.symm ▸ k864_6
  · exact hv.symm ▸ k864_7
  · exact hv.symm ▸ k864_8
  · exact hv.symm ▸ k864_9
  · exact hv.symm ▸ k864_10
  · exact hv.symm ▸ k864_11
  · exact hv.symm ▸ k864_12
#print axioms close864
end AK3.Cost13.Batch
