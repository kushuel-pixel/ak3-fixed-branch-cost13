import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix824 : List Int := [6,1,-6,1,1,6]
private def w824_0 : List Int := [1,1,-6,-1,-1,-1,6,1,-6,1,1,6]
private theorem k824_0 : ClosedSkeleton12 w824_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w824_1 : List Int := [6,6,6,6,6,-1,6,1,-6,1,1,6]
private theorem k824_1 : ClosedSkeleton12 w824_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w824_2 : List Int := [-6,1,1,1,1,1,6,1,-6,1,1,6]
private theorem k824_2 : ClosedSkeleton12 w824_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w824_3 : List Int := [1,1,-6,1,1,1,6,1,-6,1,1,6]
private theorem k824_3 : ClosedSkeleton12 w824_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w824_4 : List Int := [-1,6,-1,-1,-1,6,6,1,-6,1,1,6]
private theorem k824_4 : ClosedSkeleton12 w824_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w824_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w824_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w824_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w824_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w824_4 28 (by decide +kernel))
private def w824_5 : List Int := [-1,6,1,1,1,6,6,1,-6,1,1,6]
private theorem k824_5 : ClosedSkeleton12 w824_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w824_6 : List Int := [-6,-6,-6,-1,6,6,6,1,-6,1,1,6]
private theorem k824_6 : ClosedSkeleton12 w824_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w824_7 : List Int := [6,6,6,-1,6,6,6,1,-6,1,1,6]
private theorem k824_7 : ClosedSkeleton12 w824_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket824 : List (List Int) := [w824_0,w824_1,w824_2,w824_3,w824_4,w824_5,w824_6,w824_7]
private theorem cov824 : dfaShardWords suffix824 6 = bucket824 := by decide +kernel
theorem close824 (v : List Int) (hv : v ∈ dfaShardWords suffix824 6) : ClosedSkeleton12 v := by
  rw [cov824] at hv
  simp only [bucket824,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k824_0
  · exact hv.symm ▸ k824_1
  · exact hv.symm ▸ k824_2
  · exact hv.symm ▸ k824_3
  · exact hv.symm ▸ k824_4
  · exact hv.symm ▸ k824_5
  · exact hv.symm ▸ k824_6
  · exact hv.symm ▸ k824_7
#print axioms close824
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix825 : List Int := [-1,-6,-6,1,1,6]
private def w825_0 : List Int := [6,6,6,6,-1,-1,-1,-6,-6,1,1,6]
private theorem k825_0 : ClosedSkeleton12 w825_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w825_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w825_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w825_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w825_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w825_0 28 (by decide +kernel))
private def w825_1 : List Int := [-6,-6,-1,-6,-6,-1,-1,-6,-6,1,1,6]
private theorem k825_1 : ClosedSkeleton12 w825_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w825_2 : List Int := [-6,-6,-1,6,6,-1,-1,-6,-6,1,1,6]
private theorem k825_2 : ClosedSkeleton12 w825_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w825_3 : List Int := [-1,-1,6,-1,-1,-6,-1,-6,-6,1,1,6]
private theorem k825_3 : ClosedSkeleton12 w825_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w825_4 : List Int := [-1,6,-1,6,-1,-6,-1,-6,-6,1,1,6]
private theorem k825_4 : ClosedSkeleton12 w825_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w825_5 : List Int := [1,-6,-1,-6,1,-6,-1,-6,-6,1,1,6]
private theorem k825_5 : ClosedSkeleton12 w825_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w825_6 : List Int := [1,-6,1,-6,1,-6,-1,-6,-6,1,1,6]
private theorem k825_6 : ClosedSkeleton12 w825_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w825_7 : List Int := [6,-1,-1,-6,-6,-6,-1,-6,-6,1,1,6]
private theorem k825_7 : ClosedSkeleton12 w825_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w825_8 : List Int := [-1,6,-1,-6,-1,6,-1,-6,-6,1,1,6]
private theorem k825_8 : ClosedSkeleton12 w825_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w825_9 : List Int := [1,6,-1,6,-1,6,-1,-6,-6,1,1,6]
private theorem k825_9 : ClosedSkeleton12 w825_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w825_10 : List Int := [-1,-6,-1,-6,1,6,-1,-6,-6,1,1,6]
private theorem k825_10 : ClosedSkeleton12 w825_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w825_11 : List Int := [-6,1,6,6,1,6,-1,-6,-6,1,1,6]
private theorem k825_11 : ClosedSkeleton12 w825_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w825_12 : List Int := [1,-6,-6,1,6,6,-1,-6,-6,1,1,6]
private theorem k825_12 : ClosedSkeleton12 w825_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w825_13 : List Int := [6,-1,-1,6,6,6,-1,-6,-6,1,1,6]
private theorem k825_13 : ClosedSkeleton12 w825_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket825 : List (List Int) := [w825_0,w825_1,w825_2,w825_3,w825_4,w825_5,w825_6,w825_7,w825_8,w825_9,w825_10,w825_11,w825_12,w825_13]
private theorem cov825 : dfaShardWords suffix825 6 = bucket825 := by decide +kernel
theorem close825 (v : List Int) (hv : v ∈ dfaShardWords suffix825 6) : ClosedSkeleton12 v := by
  rw [cov825] at hv
  simp only [bucket825,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k825_0
  · exact hv.symm ▸ k825_1
  · exact hv.symm ▸ k825_2
  · exact hv.symm ▸ k825_3
  · exact hv.symm ▸ k825_4
  · exact hv.symm ▸ k825_5
  · exact hv.symm ▸ k825_6
  · exact hv.symm ▸ k825_7
  · exact hv.symm ▸ k825_8
  · exact hv.symm ▸ k825_9
  · exact hv.symm ▸ k825_10
  · exact hv.symm ▸ k825_11
  · exact hv.symm ▸ k825_12
  · exact hv.symm ▸ k825_13
#print axioms close825
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix826 : List Int := [1,-6,-6,1,1,6]
private def w826_0 : List Int := [6,6,6,6,1,1,1,-6,-6,1,1,6]
private theorem k826_0 : ClosedSkeleton12 w826_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w826_1 : List Int := [1,6,-1,-1,-6,1,1,-6,-6,1,1,6]
private theorem k826_1 : ClosedSkeleton12 w826_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w826_2 : List Int := [-6,1,-6,1,6,1,1,-6,-6,1,1,6]
private theorem k826_2 : ClosedSkeleton12 w826_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w826_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w826_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w826_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w826_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w826_2 28 (by decide +kernel))
private def w826_3 : List Int := [6,-1,-1,-1,-1,-6,1,-6,-6,1,1,6]
private theorem k826_3 : ClosedSkeleton12 w826_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w826_4 : List Int := [-1,-6,1,-6,-1,-6,1,-6,-6,1,1,6]
private theorem k826_4 : ClosedSkeleton12 w826_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w826_5 : List Int := [1,6,1,-6,1,-6,1,-6,-6,1,1,6]
private theorem k826_5 : ClosedSkeleton12 w826_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w826_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w826_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w826_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w826_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w826_5 28 (by decide +kernel))
private def w826_6 : List Int := [-6,-6,1,1,-6,-6,1,-6,-6,1,1,6]
private theorem k826_6 : ClosedSkeleton12 w826_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w826_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w826_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w826_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w826_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w826_6 28 (by decide +kernel))
private def w826_7 : List Int := [6,1,1,-6,-6,-6,1,-6,-6,1,1,6]
private theorem k826_7 : ClosedSkeleton12 w826_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w826_8 : List Int := [6,-1,-1,-1,-1,6,1,-6,-6,1,1,6]
private theorem k826_8 : ClosedSkeleton12 w826_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w826_9 : List Int := [-1,-6,1,-6,-1,6,1,-6,-6,1,1,6]
private theorem k826_9 : ClosedSkeleton12 w826_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w826_10 : List Int := [1,6,1,-6,1,6,1,-6,-6,1,1,6]
private theorem k826_10 : ClosedSkeleton12 w826_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w826_11 : List Int := [-6,-6,1,1,6,6,1,-6,-6,1,1,6]
private theorem k826_11 : ClosedSkeleton12 w826_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w826_12 : List Int := [6,1,1,6,6,6,1,-6,-6,1,1,6]
private theorem k826_12 : ClosedSkeleton12 w826_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket826 : List (List Int) := [w826_0,w826_1,w826_2,w826_3,w826_4,w826_5,w826_6,w826_7,w826_8,w826_9,w826_10,w826_11,w826_12]
private theorem cov826 : dfaShardWords suffix826 6 = bucket826 := by decide +kernel
theorem close826 (v : List Int) (hv : v ∈ dfaShardWords suffix826 6) : ClosedSkeleton12 v := by
  rw [cov826] at hv
  simp only [bucket826,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k826_0
  · exact hv.symm ▸ k826_1
  · exact hv.symm ▸ k826_2
  · exact hv.symm ▸ k826_3
  · exact hv.symm ▸ k826_4
  · exact hv.symm ▸ k826_5
  · exact hv.symm ▸ k826_6
  · exact hv.symm ▸ k826_7
  · exact hv.symm ▸ k826_8
  · exact hv.symm ▸ k826_9
  · exact hv.symm ▸ k826_10
  · exact hv.symm ▸ k826_11
  · exact hv.symm ▸ k826_12
#print axioms close826
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix827 : List Int := [-6,-6,-6,1,1,6]
private def w827_0 : List Int := [-6,1,-6,-6,-6,-1,-6,-6,-6,1,1,6]
private theorem k827_0 : ClosedSkeleton12 w827_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w827_1 : List Int := [-6,1,6,6,6,-1,-6,-6,-6,1,1,6]
private theorem k827_1 : ClosedSkeleton12 w827_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w827_2 : List Int := [-1,-6,1,1,1,1,-6,-6,-6,1,1,6]
private theorem k827_2 : ClosedSkeleton12 w827_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w827_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w827_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w827_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w827_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w827_2 28 (by decide +kernel))
private def w827_3 : List Int := [-6,-6,-6,-1,-6,1,-6,-6,-6,1,1,6]
private theorem k827_3 : ClosedSkeleton12 w827_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w827_4 : List Int := [6,6,6,-1,-6,1,-6,-6,-6,1,1,6]
private theorem k827_4 : ClosedSkeleton12 w827_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w827_5 : List Int := [-6,-1,-6,-6,-6,1,-6,-6,-6,1,1,6]
private theorem k827_5 : ClosedSkeleton12 w827_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w827_6 : List Int := [-6,-1,6,6,6,1,-6,-6,-6,1,1,6]
private theorem k827_6 : ClosedSkeleton12 w827_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w827_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w827_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w827_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w827_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w827_6 28 (by decide +kernel))
private def w827_7 : List Int := [-6,1,1,6,1,-6,-6,-6,-6,1,1,6]
private theorem k827_7 : ClosedSkeleton12 w827_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w827_8 : List Int := [6,-1,-6,1,-6,-6,-6,-6,-6,1,1,6]
private theorem k827_8 : ClosedSkeleton12 w827_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w827_9 : List Int := [6,-1,6,1,-6,-6,-6,-6,-6,1,1,6]
private theorem k827_9 : ClosedSkeleton12 w827_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket827 : List (List Int) := [w827_0,w827_1,w827_2,w827_3,w827_4,w827_5,w827_6,w827_7,w827_8,w827_9]
private theorem cov827 : dfaShardWords suffix827 6 = bucket827 := by decide +kernel
theorem close827 (v : List Int) (hv : v ∈ dfaShardWords suffix827 6) : ClosedSkeleton12 v := by
  rw [cov827] at hv
  simp only [bucket827,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k827_0
  · exact hv.symm ▸ k827_1
  · exact hv.symm ▸ k827_2
  · exact hv.symm ▸ k827_3
  · exact hv.symm ▸ k827_4
  · exact hv.symm ▸ k827_5
  · exact hv.symm ▸ k827_6
  · exact hv.symm ▸ k827_7
  · exact hv.symm ▸ k827_8
  · exact hv.symm ▸ k827_9
#print axioms close827
end AK3.Cost13.Batch
