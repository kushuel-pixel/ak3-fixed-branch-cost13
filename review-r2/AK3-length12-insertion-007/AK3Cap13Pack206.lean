import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix828 : List Int := [-1,-1,6,1,1,6]
private def w828_0 : List Int := [6,-1,-6,-1,-1,-1,-1,-1,6,1,1,6]
private theorem k828_0 : ClosedSkeleton12 w828_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w828_1 : List Int := [6,-1,6,-1,-1,-1,-1,-1,6,1,1,6]
private theorem k828_1 : ClosedSkeleton12 w828_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w828_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w828_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w828_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w828_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w828_1 28 (by decide +kernel))
private def w828_2 : List Int := [-6,-1,-1,-1,-6,-1,-1,-1,6,1,1,6]
private theorem k828_2 : ClosedSkeleton12 w828_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w828_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w828_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w828_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w828_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w828_2 28 (by decide +kernel))
private def w828_3 : List Int := [-6,1,1,1,-6,-1,-1,-1,6,1,1,6]
private theorem k828_3 : ClosedSkeleton12 w828_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w828_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w828_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w828_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w828_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w828_3 28 (by decide +kernel))
private def w828_4 : List Int := [1,1,-6,1,-6,-1,-1,-1,6,1,1,6]
private theorem k828_4 : ClosedSkeleton12 w828_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w828_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w828_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w828_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w828_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w828_4 28 (by decide +kernel))
private def w828_5 : List Int := [-1,-6,1,6,6,-1,-1,-1,6,1,1,6]
private theorem k828_5 : ClosedSkeleton12 w828_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w828_6 : List Int := [6,6,6,6,-1,-6,-1,-1,6,1,1,6]
private theorem k828_6 : ClosedSkeleton12 w828_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w828_7 : List Int := [-6,-6,-1,-6,-6,-6,-1,-1,6,1,1,6]
private theorem k828_7 : ClosedSkeleton12 w828_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w828_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w828_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w828_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w828_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w828_7 28 (by decide +kernel))
private def w828_8 : List Int := [6,6,6,6,-1,6,-1,-1,6,1,1,6]
private theorem k828_8 : ClosedSkeleton12 w828_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w828_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w828_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w828_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w828_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w828_8 28 (by decide +kernel))
private def w828_9 : List Int := [-6,-6,-1,6,6,6,-1,-1,6,1,1,6]
private theorem k828_9 : ClosedSkeleton12 w828_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket828 : List (List Int) := [w828_0,w828_1,w828_2,w828_3,w828_4,w828_5,w828_6,w828_7,w828_8,w828_9]
private theorem cov828 : dfaShardWords suffix828 6 = bucket828 := by decide +kernel
theorem close828 (v : List Int) (hv : v ∈ dfaShardWords suffix828 6) : ClosedSkeleton12 v := by
  rw [cov828] at hv
  simp only [bucket828,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k828_0
  · exact hv.symm ▸ k828_1
  · exact hv.symm ▸ k828_2
  · exact hv.symm ▸ k828_3
  · exact hv.symm ▸ k828_4
  · exact hv.symm ▸ k828_5
  · exact hv.symm ▸ k828_6
  · exact hv.symm ▸ k828_7
  · exact hv.symm ▸ k828_8
  · exact hv.symm ▸ k828_9
#print axioms close828
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix829 : List Int := [-6,-1,6,1,1,6]
private def w829_0 : List Int := [1,-6,-1,-6,-1,-1,-6,-1,6,1,1,6]
private theorem k829_0 : ClosedSkeleton12 w829_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w829_1 : List Int := [1,-6,1,-6,-1,-1,-6,-1,6,1,1,6]
private theorem k829_1 : ClosedSkeleton12 w829_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w829_2 : List Int := [-1,-6,-6,-1,6,-1,-6,-1,6,1,1,6]
private theorem k829_2 : ClosedSkeleton12 w829_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w829_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w829_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w829_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w829_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w829_2 28 (by decide +kernel))
private def w829_3 : List Int := [-1,6,-1,6,1,1,-6,-1,6,1,1,6]
private theorem k829_3 : ClosedSkeleton12 w829_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w829_4 : List Int := [1,6,6,-1,-6,1,-6,-1,6,1,1,6]
private theorem k829_4 : ClosedSkeleton12 w829_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w829_5 : List Int := [1,6,6,1,-6,1,-6,-1,6,1,1,6]
private theorem k829_5 : ClosedSkeleton12 w829_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w829_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w829_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w829_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w829_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w829_5 28 (by decide +kernel))
private def w829_6 : List Int := [1,1,1,1,6,1,-6,-1,6,1,1,6]
private theorem k829_6 : ClosedSkeleton12 w829_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w829_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w829_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w829_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w829_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w829_6 28 (by decide +kernel))
private def w829_7 : List Int := [-6,1,-6,-1,-1,-6,-6,-1,6,1,1,6]
private theorem k829_7 : ClosedSkeleton12 w829_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w829_8 : List Int := [6,6,1,-6,1,-6,-6,-1,6,1,1,6]
private theorem k829_8 : ClosedSkeleton12 w829_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w829_9 : List Int := [1,6,1,-6,-6,-6,-6,-1,6,1,1,6]
private theorem k829_9 : ClosedSkeleton12 w829_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket829 : List (List Int) := [w829_0,w829_1,w829_2,w829_3,w829_4,w829_5,w829_6,w829_7,w829_8,w829_9]
private theorem cov829 : dfaShardWords suffix829 6 = bucket829 := by decide +kernel
theorem close829 (v : List Int) (hv : v ∈ dfaShardWords suffix829 6) : ClosedSkeleton12 v := by
  rw [cov829] at hv
  simp only [bucket829,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k829_0
  · exact hv.symm ▸ k829_1
  · exact hv.symm ▸ k829_2
  · exact hv.symm ▸ k829_3
  · exact hv.symm ▸ k829_4
  · exact hv.symm ▸ k829_5
  · exact hv.symm ▸ k829_6
  · exact hv.symm ▸ k829_7
  · exact hv.symm ▸ k829_8
  · exact hv.symm ▸ k829_9
#print axioms close829
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix830 : List Int := [6,-1,6,1,1,6]
private def w830_0 : List Int := [-1,-6,-1,-6,-1,-1,6,-1,6,1,1,6]
private theorem k830_0 : ClosedSkeleton12 w830_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w830_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w830_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w830_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w830_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w830_0 28 (by decide +kernel))
private def w830_1 : List Int := [-6,1,6,6,-1,-1,6,-1,6,1,1,6]
private theorem k830_1 : ClosedSkeleton12 w830_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w830_2 : List Int := [-1,-6,-6,-1,-6,-1,6,-1,6,1,1,6]
private theorem k830_2 : ClosedSkeleton12 w830_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w830_3 : List Int := [1,-6,-6,-1,6,-1,6,-1,6,1,1,6]
private theorem k830_3 : ClosedSkeleton12 w830_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w830_4 : List Int := [-1,6,-1,-6,1,1,6,-1,6,1,1,6]
private theorem k830_4 : ClosedSkeleton12 w830_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w830_5 : List Int := [1,6,-1,6,1,1,6,-1,6,1,1,6]
private theorem k830_5 : ClosedSkeleton12 w830_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w830_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w830_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w830_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w830_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w830_5 28 (by decide +kernel))
private def w830_6 : List Int := [6,6,-1,-1,-6,1,6,-1,6,1,1,6]
private theorem k830_6 : ClosedSkeleton12 w830_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w830_7 : List Int := [-1,6,6,-1,-6,1,6,-1,6,1,1,6]
private theorem k830_7 : ClosedSkeleton12 w830_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w830_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w830_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w830_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w830_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w830_7 28 (by decide +kernel))
private def w830_8 : List Int := [-6,-1,-1,6,6,1,6,-1,6,1,1,6]
private theorem k830_8 : ClosedSkeleton12 w830_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket830 : List (List Int) := [w830_0,w830_1,w830_2,w830_3,w830_4,w830_5,w830_6,w830_7,w830_8]
private theorem cov830 : dfaShardWords suffix830 6 = bucket830 := by decide +kernel
theorem close830 (v : List Int) (hv : v ∈ dfaShardWords suffix830 6) : ClosedSkeleton12 v := by
  rw [cov830] at hv
  simp only [bucket830,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k830_0
  · exact hv.symm ▸ k830_1
  · exact hv.symm ▸ k830_2
  · exact hv.symm ▸ k830_3
  · exact hv.symm ▸ k830_4
  · exact hv.symm ▸ k830_5
  · exact hv.symm ▸ k830_6
  · exact hv.symm ▸ k830_7
  · exact hv.symm ▸ k830_8
#print axioms close830
end AK3.Cost13.Batch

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
