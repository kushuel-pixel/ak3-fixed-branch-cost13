import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix176 : List Int := [6,1,-6,-1,6,-1]
private def w176_0 : List Int := [-1,-6,-1,-1,-1,-1,6,1,-6,-1,6,-1]
private theorem k176_0 : ClosedSkeleton12 w176_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w176_1 : List Int := [-1,-1,-1,-6,-1,-1,6,1,-6,-1,6,-1]
private theorem k176_1 : ClosedSkeleton12 w176_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w176_2 : List Int := [1,1,1,-6,-1,-1,6,1,-6,-1,6,-1]
private theorem k176_2 : ClosedSkeleton12 w176_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w176_3 : List Int := [-6,-6,-6,-1,-6,-1,6,1,-6,-1,6,-1]
private theorem k176_3 : ClosedSkeleton12 w176_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w176_4 : List Int := [6,6,6,-1,-6,-1,6,1,-6,-1,6,-1]
private theorem k176_4 : ClosedSkeleton12 w176_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w176_5 : List Int := [-6,-1,-6,-6,-6,-1,6,1,-6,-1,6,-1]
private theorem k176_5 : ClosedSkeleton12 w176_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w176_6 : List Int := [-6,-1,6,6,6,-1,6,1,-6,-1,6,-1]
private theorem k176_6 : ClosedSkeleton12 w176_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w176_7 : List Int := [6,-1,-1,-1,6,1,6,1,-6,-1,6,-1]
private theorem k176_7 : ClosedSkeleton12 w176_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w176_8 : List Int := [6,1,1,1,6,1,6,1,-6,-1,6,-1]
private theorem k176_8 : ClosedSkeleton12 w176_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w176_9 : List Int := [6,-1,-1,-6,-1,6,6,1,-6,-1,6,-1]
private theorem k176_9 : ClosedSkeleton12 w176_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w176_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w176_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w176_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w176_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w176_9 28 (by decide +kernel))
private def w176_10 : List Int := [-6,1,6,-1,6,6,6,1,-6,-1,6,-1]
private theorem k176_10 : ClosedSkeleton12 w176_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w176_11 : List Int := [-6,1,6,1,6,6,6,1,-6,-1,6,-1]
private theorem k176_11 : ClosedSkeleton12 w176_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w176_12 : List Int := [6,6,1,6,6,6,6,1,-6,-1,6,-1]
private theorem k176_12 : ClosedSkeleton12 w176_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w176_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w176_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w176_12 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w176_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w176_12 28 (by decide +kernel))
def bucket176 : List (List Int) := [w176_0,w176_1,w176_2,w176_3,w176_4,w176_5,w176_6,w176_7,w176_8,w176_9,w176_10,w176_11,w176_12]
private theorem cov176 : dfaShardWords suffix176 6 = bucket176 := by decide +kernel
theorem close176 (v : List Int) (hv : v ∈ dfaShardWords suffix176 6) : ClosedSkeleton12 v := by
  rw [cov176] at hv
  simp only [bucket176,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k176_0
  · exact hv.symm ▸ k176_1
  · exact hv.symm ▸ k176_2
  · exact hv.symm ▸ k176_3
  · exact hv.symm ▸ k176_4
  · exact hv.symm ▸ k176_5
  · exact hv.symm ▸ k176_6
  · exact hv.symm ▸ k176_7
  · exact hv.symm ▸ k176_8
  · exact hv.symm ▸ k176_9
  · exact hv.symm ▸ k176_10
  · exact hv.symm ▸ k176_11
  · exact hv.symm ▸ k176_12
#print axioms close176
end AK3.Cost13.Batch
