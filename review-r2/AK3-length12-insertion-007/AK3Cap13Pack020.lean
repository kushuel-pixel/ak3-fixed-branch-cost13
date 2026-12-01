import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix83 : List Int := [6,-1,-1,-1,-6,-1]
private def w83_0 : List Int := [-1,-1,-1,-1,-1,-1,6,-1,-1,-1,-6,-1]
private theorem k83_0 : ClosedSkeleton12 w83_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w83_1 : List Int := [-6,1,1,6,-1,-1,6,-1,-1,-1,-6,-1]
private theorem k83_1 : ClosedSkeleton12 w83_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w83_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w83_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w83_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w83_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w83_1 28 (by decide +kernel))
private def w83_2 : List Int := [6,1,6,-1,-6,-1,6,-1,-1,-1,-6,-1]
private theorem k83_2 : ClosedSkeleton12 w83_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w83_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w83_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w83_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w83_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w83_2 28 (by decide +kernel))
private def w83_3 : List Int := [1,-6,-1,-1,6,-1,6,-1,-1,-1,-6,-1]
private theorem k83_3 : ClosedSkeleton12 w83_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w83_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w83_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w83_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w83_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w83_3 28 (by decide +kernel))
private def w83_4 : List Int := [1,-6,1,1,6,-1,6,-1,-1,-1,-6,-1]
private theorem k83_4 : ClosedSkeleton12 w83_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w83_5 : List Int := [1,1,1,1,1,1,6,-1,-1,-1,-6,-1]
private theorem k83_5 : ClosedSkeleton12 w83_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w83_6 : List Int := [6,6,-1,-6,-6,1,6,-1,-1,-1,-6,-1]
private theorem k83_6 : ClosedSkeleton12 w83_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w83_7 : List Int := [1,1,-6,-1,-1,6,6,-1,-1,-1,-6,-1]
private theorem k83_7 : ClosedSkeleton12 w83_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w83_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w83_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w83_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w83_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w83_7 28 (by decide +kernel))
private def w83_8 : List Int := [6,6,6,6,6,6,6,-1,-1,-1,-6,-1]
private theorem k83_8 : ClosedSkeleton12 w83_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket83 : List (List Int) := [w83_0,w83_1,w83_2,w83_3,w83_4,w83_5,w83_6,w83_7,w83_8]
private theorem cov83 : dfaShardWords suffix83 6 = bucket83 := by decide +kernel
theorem close83 (v : List Int) (hv : v ∈ dfaShardWords suffix83 6) : ClosedSkeleton12 v := by
  rw [cov83] at hv
  simp only [bucket83,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k83_0
  · exact hv.symm ▸ k83_1
  · exact hv.symm ▸ k83_2
  · exact hv.symm ▸ k83_3
  · exact hv.symm ▸ k83_4
  · exact hv.symm ▸ k83_5
  · exact hv.symm ▸ k83_6
  · exact hv.symm ▸ k83_7
  · exact hv.symm ▸ k83_8
#print axioms close83
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix84 : List Int := [-1,-6,-1,-1,-6,-1]
private def w84_0 : List Int := [-6,-6,-1,-6,-1,-1,-1,-6,-1,-1,-6,-1]
private theorem k84_0 : ClosedSkeleton12 w84_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w84_1 : List Int := [-6,-6,-1,6,-1,-1,-1,-6,-1,-1,-6,-1]
private theorem k84_1 : ClosedSkeleton12 w84_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w84_2 : List Int := [-1,-1,6,1,-6,-1,-1,-6,-1,-1,-6,-1]
private theorem k84_2 : ClosedSkeleton12 w84_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w84_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w84_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w84_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w84_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w84_2 28 (by decide +kernel))
private def w84_3 : List Int := [6,1,-6,-6,-6,-1,-1,-6,-1,-1,-6,-1]
private theorem k84_3 : ClosedSkeleton12 w84_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w84_4 : List Int := [1,6,1,6,6,-1,-1,-6,-1,-1,-6,-1]
private theorem k84_4 : ClosedSkeleton12 w84_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w84_5 : List Int := [6,1,6,6,6,-1,-1,-6,-1,-1,-6,-1]
private theorem k84_5 : ClosedSkeleton12 w84_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w84_6 : List Int := [6,6,-1,-1,-1,-6,-1,-6,-1,-1,-6,-1]
private theorem k84_6 : ClosedSkeleton12 w84_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w84_7 : List Int := [-1,6,6,-1,-1,-6,-1,-6,-1,-1,-6,-1]
private theorem k84_7 : ClosedSkeleton12 w84_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w84_8 : List Int := [6,6,1,1,1,-6,-1,-6,-1,-1,-6,-1]
private theorem k84_8 : ClosedSkeleton12 w84_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w84_9 : List Int := [1,1,6,6,1,-6,-1,-6,-1,-1,-6,-1]
private theorem k84_9 : ClosedSkeleton12 w84_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w84_10 : List Int := [-6,-1,6,1,-6,-6,-1,-6,-1,-1,-6,-1]
private theorem k84_10 : ClosedSkeleton12 w84_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w84_11 : List Int := [-6,1,1,6,1,6,-1,-6,-1,-1,-6,-1]
private theorem k84_11 : ClosedSkeleton12 w84_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w84_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w84_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w84_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w84_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w84_11 28 (by decide +kernel))
private def w84_12 : List Int := [-1,-6,-1,-1,6,6,-1,-6,-1,-1,-6,-1]
private theorem k84_12 : ClosedSkeleton12 w84_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket84 : List (List Int) := [w84_0,w84_1,w84_2,w84_3,w84_4,w84_5,w84_6,w84_7,w84_8,w84_9,w84_10,w84_11,w84_12]
private theorem cov84 : dfaShardWords suffix84 6 = bucket84 := by decide +kernel
theorem close84 (v : List Int) (hv : v ∈ dfaShardWords suffix84 6) : ClosedSkeleton12 v := by
  rw [cov84] at hv
  simp only [bucket84,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k84_0
  · exact hv.symm ▸ k84_1
  · exact hv.symm ▸ k84_2
  · exact hv.symm ▸ k84_3
  · exact hv.symm ▸ k84_4
  · exact hv.symm ▸ k84_5
  · exact hv.symm ▸ k84_6
  · exact hv.symm ▸ k84_7
  · exact hv.symm ▸ k84_8
  · exact hv.symm ▸ k84_9
  · exact hv.symm ▸ k84_10
  · exact hv.symm ▸ k84_11
  · exact hv.symm ▸ k84_12
#print axioms close84
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix85 : List Int := [1,-6,-1,-1,-6,-1]
private def w85_0 : List Int := [-6,-6,-1,-6,1,1,1,-6,-1,-1,-6,-1]
private theorem k85_0 : ClosedSkeleton12 w85_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w85_1 : List Int := [-6,-6,-1,6,1,1,1,-6,-1,-1,-6,-1]
private theorem k85_1 : ClosedSkeleton12 w85_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w85_2 : List Int := [-6,-1,-1,-1,-6,1,1,-6,-1,-1,-6,-1]
private theorem k85_2 : ClosedSkeleton12 w85_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w85_3 : List Int := [-6,1,1,1,-6,1,1,-6,-1,-1,-6,-1]
private theorem k85_3 : ClosedSkeleton12 w85_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w85_4 : List Int := [1,1,-6,1,-6,1,1,-6,-1,-1,-6,-1]
private theorem k85_4 : ClosedSkeleton12 w85_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w85_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w85_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w85_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w85_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w85_4 28 (by decide +kernel))
private def w85_5 : List Int := [-1,-6,1,6,6,1,1,-6,-1,-1,-6,-1]
private theorem k85_5 : ClosedSkeleton12 w85_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w85_6 : List Int := [1,-6,-6,-1,-1,-6,1,-6,-1,-1,-6,-1]
private theorem k85_6 : ClosedSkeleton12 w85_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w85_7 : List Int := [-1,-1,-6,-6,1,-6,1,-6,-1,-1,-6,-1]
private theorem k85_7 : ClosedSkeleton12 w85_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w85_8 : List Int := [-6,1,-6,1,-6,-6,1,-6,-1,-1,-6,-1]
private theorem k85_8 : ClosedSkeleton12 w85_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w85_9 : List Int := [-6,-6,1,-6,-6,-6,1,-6,-1,-1,-6,-1]
private theorem k85_9 : ClosedSkeleton12 w85_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w85_10 : List Int := [-6,-1,-1,-6,1,6,1,-6,-1,-1,-6,-1]
private theorem k85_10 : ClosedSkeleton12 w85_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w85_11 : List Int := [1,6,-1,-1,6,6,1,-6,-1,-1,-6,-1]
private theorem k85_11 : ClosedSkeleton12 w85_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w85_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w85_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w85_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w85_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w85_11 28 (by decide +kernel))
private def w85_12 : List Int := [-6,-6,1,6,6,6,1,-6,-1,-1,-6,-1]
private theorem k85_12 : ClosedSkeleton12 w85_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket85 : List (List Int) := [w85_0,w85_1,w85_2,w85_3,w85_4,w85_5,w85_6,w85_7,w85_8,w85_9,w85_10,w85_11,w85_12]
private theorem cov85 : dfaShardWords suffix85 6 = bucket85 := by decide +kernel
theorem close85 (v : List Int) (hv : v ∈ dfaShardWords suffix85 6) : ClosedSkeleton12 v := by
  rw [cov85] at hv
  simp only [bucket85,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k85_0
  · exact hv.symm ▸ k85_1
  · exact hv.symm ▸ k85_2
  · exact hv.symm ▸ k85_3
  · exact hv.symm ▸ k85_4
  · exact hv.symm ▸ k85_5
  · exact hv.symm ▸ k85_6
  · exact hv.symm ▸ k85_7
  · exact hv.symm ▸ k85_8
  · exact hv.symm ▸ k85_9
  · exact hv.symm ▸ k85_10
  · exact hv.symm ▸ k85_11
  · exact hv.symm ▸ k85_12
#print axioms close85
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix86 : List Int := [-6,-6,-1,-1,-6,-1]
private def w86_0 : List Int := [1,6,1,-6,-1,-1,-6,-6,-1,-1,-6,-1]
private theorem k86_0 : ClosedSkeleton12 w86_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w86_1 : List Int := [-1,6,6,1,-6,-1,-6,-6,-1,-1,-6,-1]
private theorem k86_1 : ClosedSkeleton12 w86_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w86_2 : List Int := [-6,-6,-6,-6,-6,-1,-6,-6,-1,-1,-6,-1]
private theorem k86_2 : ClosedSkeleton12 w86_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w86_3 : List Int := [6,1,1,1,1,1,-6,-6,-1,-1,-6,-1]
private theorem k86_3 : ClosedSkeleton12 w86_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w86_4 : List Int := [-1,-6,1,-6,1,1,-6,-6,-1,-1,-6,-1]
private theorem k86_4 : ClosedSkeleton12 w86_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w86_5 : List Int := [1,-6,-6,1,-6,1,-6,-6,-1,-1,-6,-1]
private theorem k86_5 : ClosedSkeleton12 w86_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w86_6 : List Int := [-1,-1,-1,6,-1,-6,-6,-6,-1,-1,-6,-1]
private theorem k86_6 : ClosedSkeleton12 w86_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w86_7 : List Int := [1,1,1,6,-1,-6,-6,-6,-1,-1,-6,-1]
private theorem k86_7 : ClosedSkeleton12 w86_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w86_8 : List Int := [6,-1,-6,-6,-6,-6,-6,-6,-1,-1,-6,-1]
private theorem k86_8 : ClosedSkeleton12 w86_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket86 : List (List Int) := [w86_0,w86_1,w86_2,w86_3,w86_4,w86_5,w86_6,w86_7,w86_8]
private theorem cov86 : dfaShardWords suffix86 6 = bucket86 := by decide +kernel
theorem close86 (v : List Int) (hv : v ∈ dfaShardWords suffix86 6) : ClosedSkeleton12 v := by
  rw [cov86] at hv
  simp only [bucket86,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k86_0
  · exact hv.symm ▸ k86_1
  · exact hv.symm ▸ k86_2
  · exact hv.symm ▸ k86_3
  · exact hv.symm ▸ k86_4
  · exact hv.symm ▸ k86_5
  · exact hv.symm ▸ k86_6
  · exact hv.symm ▸ k86_7
  · exact hv.symm ▸ k86_8
#print axioms close86
end AK3.Cost13.Batch
