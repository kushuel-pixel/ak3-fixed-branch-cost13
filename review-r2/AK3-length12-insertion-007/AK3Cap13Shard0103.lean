import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix103 : List Int := [-6,1,6,-1,-6,-1]
private def w103_0 : List Int := [-1,-6,-1,-1,-1,-1,-6,1,6,-1,-6,-1]
private theorem k103_0 : ClosedSkeleton12 w103_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w103_1 : List Int := [-1,-1,-1,-6,-1,-1,-6,1,6,-1,-6,-1]
private theorem k103_1 : ClosedSkeleton12 w103_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w103_2 : List Int := [1,1,1,-6,-1,-1,-6,1,6,-1,-6,-1]
private theorem k103_2 : ClosedSkeleton12 w103_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w103_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w103_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w103_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w103_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w103_2 28 (by decide +kernel))
private def w103_3 : List Int := [-6,-6,-6,-1,-6,-1,-6,1,6,-1,-6,-1]
private theorem k103_3 : ClosedSkeleton12 w103_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w103_4 : List Int := [6,6,6,-1,-6,-1,-6,1,6,-1,-6,-1]
private theorem k103_4 : ClosedSkeleton12 w103_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w103_5 : List Int := [-6,-1,-6,-6,-6,-1,-6,1,6,-1,-6,-1]
private theorem k103_5 : ClosedSkeleton12 w103_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w103_6 : List Int := [-6,-1,6,6,6,-1,-6,1,6,-1,-6,-1]
private theorem k103_6 : ClosedSkeleton12 w103_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w103_7 : List Int := [6,-1,-1,-1,6,1,-6,1,6,-1,-6,-1]
private theorem k103_7 : ClosedSkeleton12 w103_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w103_8 : List Int := [6,1,1,1,6,1,-6,1,6,-1,-6,-1]
private theorem k103_8 : ClosedSkeleton12 w103_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w103_9 : List Int := [-6,-1,-1,6,-1,-6,-6,1,6,-1,-6,-1]
private theorem k103_9 : ClosedSkeleton12 w103_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w103_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w103_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w103_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w103_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w103_9 28 (by decide +kernel))
private def w103_10 : List Int := [-6,-1,-1,6,1,-6,-6,1,6,-1,-6,-1]
private theorem k103_10 : ClosedSkeleton12 w103_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w103_11 : List Int := [6,1,-6,-1,-6,-6,-6,1,6,-1,-6,-1]
private theorem k103_11 : ClosedSkeleton12 w103_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w103_12 : List Int := [6,6,1,-6,-6,-6,-6,1,6,-1,-6,-1]
private theorem k103_12 : ClosedSkeleton12 w103_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w103_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w103_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w103_12 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w103_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w103_12 28 (by decide +kernel))
def bucket103 : List (List Int) := [w103_0,w103_1,w103_2,w103_3,w103_4,w103_5,w103_6,w103_7,w103_8,w103_9,w103_10,w103_11,w103_12]
private theorem cov103 : dfaShardWords suffix103 6 = bucket103 := by decide +kernel
theorem close103 (v : List Int) (hv : v ∈ dfaShardWords suffix103 6) : ClosedSkeleton12 v := by
  rw [cov103] at hv
  simp only [bucket103,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k103_0
  · exact hv.symm ▸ k103_1
  · exact hv.symm ▸ k103_2
  · exact hv.symm ▸ k103_3
  · exact hv.symm ▸ k103_4
  · exact hv.symm ▸ k103_5
  · exact hv.symm ▸ k103_6
  · exact hv.symm ▸ k103_7
  · exact hv.symm ▸ k103_8
  · exact hv.symm ▸ k103_9
  · exact hv.symm ▸ k103_10
  · exact hv.symm ▸ k103_11
  · exact hv.symm ▸ k103_12
#print axioms close103
end AK3.Cost13.Batch
