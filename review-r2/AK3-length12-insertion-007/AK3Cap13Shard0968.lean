import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix968 : List Int := [6,1,6,6,6,6]
private def w968_0 : List Int := [-1,6,-1,-6,-1,-1,6,1,6,6,6,6]
private theorem k968_0 : ClosedSkeleton12 w968_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w968_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w968_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w968_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w968_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w968_0 28 (by decide +kernel))
private def w968_1 : List Int := [1,6,-1,6,-1,-1,6,1,6,6,6,6]
private theorem k968_1 : ClosedSkeleton12 w968_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w968_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w968_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w968_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w968_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w968_1 28 (by decide +kernel))
private def w968_2 : List Int := [-6,-6,-1,-1,-6,-1,6,1,6,6,6,6]
private theorem k968_2 : ClosedSkeleton12 w968_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w968_3 : List Int := [1,-6,-6,1,6,-1,6,1,6,6,6,6]
private theorem k968_3 : ClosedSkeleton12 w968_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w968_4 : List Int := [6,-1,-1,6,6,-1,6,1,6,6,6,6]
private theorem k968_4 : ClosedSkeleton12 w968_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w968_5 : List Int := [1,6,1,6,1,1,6,1,6,6,6,6]
private theorem k968_5 : ClosedSkeleton12 w968_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w968_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w968_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w968_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w968_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w968_5 28 (by decide +kernel))
private def w968_6 : List Int := [6,1,6,6,1,1,6,1,6,6,6,6]
private theorem k968_6 : ClosedSkeleton12 w968_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w968_7 : List Int := [-1,-6,-6,-1,-6,1,6,1,6,6,6,6]
private theorem k968_7 : ClosedSkeleton12 w968_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w968_8 : List Int := [1,-6,-6,-1,6,1,6,1,6,6,6,6]
private theorem k968_8 : ClosedSkeleton12 w968_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w968_9 : List Int := [-6,1,6,-1,-1,6,6,1,6,6,6,6]
private theorem k968_9 : ClosedSkeleton12 w968_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w968_10 : List Int := [6,6,1,6,-1,6,6,1,6,6,6,6]
private theorem k968_10 : ClosedSkeleton12 w968_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w968_11 : List Int := [-6,1,6,1,1,6,6,1,6,6,6,6]
private theorem k968_11 : ClosedSkeleton12 w968_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w968_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w968_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w968_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w968_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w968_11 28 (by decide +kernel))
private def w968_12 : List Int := [6,6,1,6,1,6,6,1,6,6,6,6]
private theorem k968_12 : ClosedSkeleton12 w968_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w968_13 : List Int := [1,1,-6,-1,6,6,6,1,6,6,6,6]
private theorem k968_13 : ClosedSkeleton12 w968_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket968 : List (List Int) := [w968_0,w968_1,w968_2,w968_3,w968_4,w968_5,w968_6,w968_7,w968_8,w968_9,w968_10,w968_11,w968_12,w968_13]
private theorem cov968 : dfaShardWords suffix968 6 = bucket968 := by decide +kernel
theorem close968 (v : List Int) (hv : v ∈ dfaShardWords suffix968 6) : ClosedSkeleton12 v := by
  rw [cov968] at hv
  simp only [bucket968,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k968_0
  · exact hv.symm ▸ k968_1
  · exact hv.symm ▸ k968_2
  · exact hv.symm ▸ k968_3
  · exact hv.symm ▸ k968_4
  · exact hv.symm ▸ k968_5
  · exact hv.symm ▸ k968_6
  · exact hv.symm ▸ k968_7
  · exact hv.symm ▸ k968_8
  · exact hv.symm ▸ k968_9
  · exact hv.symm ▸ k968_10
  · exact hv.symm ▸ k968_11
  · exact hv.symm ▸ k968_12
  · exact hv.symm ▸ k968_13
#print axioms close968
end AK3.Cost13.Batch
