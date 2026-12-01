import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix101 : List Int := [6,-1,6,-1,-6,-1]
private def w101_0 : List Int := [1,6,-1,-1,-1,-1,6,-1,6,-1,-6,-1]
private theorem k101_0 : ClosedSkeleton12 w101_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w101_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w101_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w101_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w101_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w101_0 28 (by decide +kernel))
private def w101_1 : List Int := [-6,-6,1,6,-1,-1,6,-1,6,-1,-6,-1]
private theorem k101_1 : ClosedSkeleton12 w101_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w101_2 : List Int := [-1,-1,-6,-1,-6,-1,6,-1,6,-1,-6,-1]
private theorem k101_2 : ClosedSkeleton12 w101_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w101_3 : List Int := [-1,-1,-6,1,-6,-1,6,-1,6,-1,-6,-1]
private theorem k101_3 : ClosedSkeleton12 w101_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w101_4 : List Int := [-6,-6,-6,1,6,-1,6,-1,6,-1,-6,-1]
private theorem k101_4 : ClosedSkeleton12 w101_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w101_5 : List Int := [6,6,6,1,6,-1,6,-1,6,-1,-6,-1]
private theorem k101_5 : ClosedSkeleton12 w101_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w101_6 : List Int := [1,-6,-1,6,6,-1,6,-1,6,-1,-6,-1]
private theorem k101_6 : ClosedSkeleton12 w101_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w101_7 : List Int := [1,-6,1,6,6,-1,6,-1,6,-1,-6,-1]
private theorem k101_7 : ClosedSkeleton12 w101_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w101_8 : List Int := [-6,1,1,-6,-1,6,6,-1,6,-1,-6,-1]
private theorem k101_8 : ClosedSkeleton12 w101_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w101_9 : List Int := [1,1,-6,-6,-1,6,6,-1,6,-1,-6,-1]
private theorem k101_9 : ClosedSkeleton12 w101_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w101_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w101_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w101_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w101_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w101_9 28 (by decide +kernel))
private def w101_10 : List Int := [-1,-6,-6,1,1,6,6,-1,6,-1,-6,-1]
private theorem k101_10 : ClosedSkeleton12 w101_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w101_11 : List Int := [-6,1,-6,-1,6,6,6,-1,6,-1,-6,-1]
private theorem k101_11 : ClosedSkeleton12 w101_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w101_12 : List Int := [6,1,-6,1,6,6,6,-1,6,-1,-6,-1]
private theorem k101_12 : ClosedSkeleton12 w101_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket101 : List (List Int) := [w101_0,w101_1,w101_2,w101_3,w101_4,w101_5,w101_6,w101_7,w101_8,w101_9,w101_10,w101_11,w101_12]
private theorem cov101 : dfaShardWords suffix101 6 = bucket101 := by decide +kernel
theorem close101 (v : List Int) (hv : v ∈ dfaShardWords suffix101 6) : ClosedSkeleton12 v := by
  rw [cov101] at hv
  simp only [bucket101,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k101_0
  · exact hv.symm ▸ k101_1
  · exact hv.symm ▸ k101_2
  · exact hv.symm ▸ k101_3
  · exact hv.symm ▸ k101_4
  · exact hv.symm ▸ k101_5
  · exact hv.symm ▸ k101_6
  · exact hv.symm ▸ k101_7
  · exact hv.symm ▸ k101_8
  · exact hv.symm ▸ k101_9
  · exact hv.symm ▸ k101_10
  · exact hv.symm ▸ k101_11
  · exact hv.symm ▸ k101_12
#print axioms close101
end AK3.Cost13.Batch
