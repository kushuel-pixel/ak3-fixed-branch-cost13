import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix831 : List Int := [1,1,6,1,1,6]
private def w831_0 : List Int := [-6,-6,-1,-6,1,1,1,1,6,1,1,6]
private theorem k831_0 : ClosedSkeleton12 w831_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w831_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w831_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w831_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w831_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w831_0 28 (by decide +kernel))
private def w831_1 : List Int := [-6,-6,-1,6,1,1,1,1,6,1,1,6]
private theorem k831_1 : ClosedSkeleton12 w831_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w831_2 : List Int := [-6,-1,-1,-1,-6,1,1,1,6,1,1,6]
private theorem k831_2 : ClosedSkeleton12 w831_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w831_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w831_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w831_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w831_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w831_2 28 (by decide +kernel))
private def w831_3 : List Int := [-6,1,1,1,-6,1,1,1,6,1,1,6]
private theorem k831_3 : ClosedSkeleton12 w831_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w831_4 : List Int := [1,1,-6,1,-6,1,1,1,6,1,1,6]
private theorem k831_4 : ClosedSkeleton12 w831_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w831_5 : List Int := [-1,-6,1,6,6,1,1,1,6,1,1,6]
private theorem k831_5 : ClosedSkeleton12 w831_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w831_6 : List Int := [1,-6,-6,-1,-1,-6,1,1,6,1,1,6]
private theorem k831_6 : ClosedSkeleton12 w831_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w831_7 : List Int := [-1,-1,-6,-6,1,-6,1,1,6,1,1,6]
private theorem k831_7 : ClosedSkeleton12 w831_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w831_8 : List Int := [-6,1,-6,1,-6,-6,1,1,6,1,1,6]
private theorem k831_8 : ClosedSkeleton12 w831_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w831_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w831_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w831_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w831_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w831_8 28 (by decide +kernel))
private def w831_9 : List Int := [-6,-6,1,-6,-6,-6,1,1,6,1,1,6]
private theorem k831_9 : ClosedSkeleton12 w831_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w831_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w831_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w831_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w831_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w831_9 28 (by decide +kernel))
private def w831_10 : List Int := [-6,-1,-1,-6,1,6,1,1,6,1,1,6]
private theorem k831_10 : ClosedSkeleton12 w831_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w831_11 : List Int := [1,6,-1,-1,6,6,1,1,6,1,1,6]
private theorem k831_11 : ClosedSkeleton12 w831_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w831_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w831_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w831_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w831_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w831_11 28 (by decide +kernel))
private def w831_12 : List Int := [-6,-6,1,6,6,6,1,1,6,1,1,6]
private theorem k831_12 : ClosedSkeleton12 w831_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket831 : List (List Int) := [w831_0,w831_1,w831_2,w831_3,w831_4,w831_5,w831_6,w831_7,w831_8,w831_9,w831_10,w831_11,w831_12]
private theorem cov831 : dfaShardWords suffix831 6 = bucket831 := by decide +kernel
theorem close831 (v : List Int) (hv : v ∈ dfaShardWords suffix831 6) : ClosedSkeleton12 v := by
  rw [cov831] at hv
  simp only [bucket831,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k831_0
  · exact hv.symm ▸ k831_1
  · exact hv.symm ▸ k831_2
  · exact hv.symm ▸ k831_3
  · exact hv.symm ▸ k831_4
  · exact hv.symm ▸ k831_5
  · exact hv.symm ▸ k831_6
  · exact hv.symm ▸ k831_7
  · exact hv.symm ▸ k831_8
  · exact hv.symm ▸ k831_9
  · exact hv.symm ▸ k831_10
  · exact hv.symm ▸ k831_11
  · exact hv.symm ▸ k831_12
#print axioms close831
end AK3.Cost13.Batch
