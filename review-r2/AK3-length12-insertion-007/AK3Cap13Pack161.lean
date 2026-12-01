import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix647 : List Int := [6,6,6,6,1,-6]
private def w647_0 : List Int := [6,-1,-1,-6,-1,-1,6,6,6,6,1,-6]
private theorem k647_0 : ClosedSkeleton12 w647_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w647_1 : List Int := [-1,-6,1,1,-6,-1,6,6,6,6,1,-6]
private theorem k647_1 : ClosedSkeleton12 w647_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w647_2 : List Int := [-6,1,6,-1,6,-1,6,6,6,6,1,-6]
private theorem k647_2 : ClosedSkeleton12 w647_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w647_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w647_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w647_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w647_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w647_2 28 (by decide +kernel))
private def w647_3 : List Int := [-6,1,6,1,6,-1,6,6,6,6,1,-6]
private theorem k647_3 : ClosedSkeleton12 w647_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w647_4 : List Int := [6,6,1,6,6,-1,6,6,6,6,1,-6]
private theorem k647_4 : ClosedSkeleton12 w647_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w647_5 : List Int := [-6,-1,-1,-6,1,1,6,6,6,6,1,-6]
private theorem k647_5 : ClosedSkeleton12 w647_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w647_6 : List Int := [6,-1,-6,-1,-6,1,6,6,6,6,1,-6]
private theorem k647_6 : ClosedSkeleton12 w647_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w647_7 : List Int := [6,-1,6,-1,-6,1,6,6,6,6,1,-6]
private theorem k647_7 : ClosedSkeleton12 w647_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w647_8 : List Int := [1,6,-1,-1,6,1,6,6,6,6,1,-6]
private theorem k647_8 : ClosedSkeleton12 w647_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w647_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w647_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w647_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w647_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w647_8 28 (by decide +kernel))
private def w647_9 : List Int := [-6,-6,1,6,6,1,6,6,6,6,1,-6]
private theorem k647_9 : ClosedSkeleton12 w647_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w647_10 : List Int := [1,-6,-1,-6,-1,6,6,6,6,6,1,-6]
private theorem k647_10 : ClosedSkeleton12 w647_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w647_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w647_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w647_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w647_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w647_10 28 (by decide +kernel))
private def w647_11 : List Int := [1,-6,1,-6,-1,6,6,6,6,6,1,-6]
private theorem k647_11 : ClosedSkeleton12 w647_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w647_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w647_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w647_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w647_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w647_11 28 (by decide +kernel))
private def w647_12 : List Int := [-1,-1,6,1,1,6,6,6,6,6,1,-6]
private theorem k647_12 : ClosedSkeleton12 w647_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w647_13 : List Int := [6,1,-6,-6,1,6,6,6,6,6,1,-6]
private theorem k647_13 : ClosedSkeleton12 w647_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w647_14 : List Int := [-1,-6,-6,-1,6,6,6,6,6,6,1,-6]
private theorem k647_14 : ClosedSkeleton12 w647_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket647 : List (List Int) := [w647_0,w647_1,w647_2,w647_3,w647_4,w647_5,w647_6,w647_7,w647_8,w647_9,w647_10,w647_11,w647_12,w647_13,w647_14]
private theorem cov647 : dfaShardWords suffix647 6 = bucket647 := by decide +kernel
theorem close647 (v : List Int) (hv : v ∈ dfaShardWords suffix647 6) : ClosedSkeleton12 v := by
  rw [cov647] at hv
  simp only [bucket647,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k647_0
  · exact hv.symm ▸ k647_1
  · exact hv.symm ▸ k647_2
  · exact hv.symm ▸ k647_3
  · exact hv.symm ▸ k647_4
  · exact hv.symm ▸ k647_5
  · exact hv.symm ▸ k647_6
  · exact hv.symm ▸ k647_7
  · exact hv.symm ▸ k647_8
  · exact hv.symm ▸ k647_9
  · exact hv.symm ▸ k647_10
  · exact hv.symm ▸ k647_11
  · exact hv.symm ▸ k647_12
  · exact hv.symm ▸ k647_13
  · exact hv.symm ▸ k647_14
#print axioms close647
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix648 : List Int := [-1,-1,-1,-1,-6,-6]
private def w648_0 : List Int := [-6,1,-6,-6,-6,-1,-1,-1,-1,-1,-6,-6]
private theorem k648_0 : ClosedSkeleton12 w648_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w648_0 4 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w648_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w648_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w648_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w648_0 28 (by decide +kernel))
private def w648_1 : List Int := [-6,1,6,6,6,-1,-1,-1,-1,-1,-6,-6]
private theorem k648_1 : ClosedSkeleton12 w648_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w648_2 : List Int := [-6,1,1,6,1,-6,-1,-1,-1,-1,-6,-6]
private theorem k648_2 : ClosedSkeleton12 w648_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w648_3 : List Int := [6,-1,-6,1,-6,-6,-1,-1,-1,-1,-6,-6]
private theorem k648_3 : ClosedSkeleton12 w648_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w648_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w648_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w648_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w648_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w648_3 28 (by decide +kernel))
private def w648_4 : List Int := [6,-1,6,1,-6,-6,-1,-1,-1,-1,-6,-6]
private theorem k648_4 : ClosedSkeleton12 w648_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w648_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w648_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w648_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w648_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w648_4 28 (by decide +kernel))
private def w648_5 : List Int := [-6,-6,-1,-1,-1,6,-1,-1,-1,-1,-6,-6]
private theorem k648_5 : ClosedSkeleton12 w648_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w648_6 : List Int := [-6,-6,1,1,1,6,-1,-1,-1,-1,-6,-6]
private theorem k648_6 : ClosedSkeleton12 w648_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w648_7 : List Int := [6,1,1,-6,1,6,-1,-1,-1,-1,-6,-6]
private theorem k648_7 : ClosedSkeleton12 w648_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w648_8 : List Int := [6,1,1,6,1,6,-1,-1,-1,-1,-6,-6]
private theorem k648_8 : ClosedSkeleton12 w648_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w648_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w648_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w648_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w648_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w648_8 28 (by decide +kernel))
private def w648_9 : List Int := [-6,-1,6,1,6,6,-1,-1,-1,-1,-6,-6]
private theorem k648_9 : ClosedSkeleton12 w648_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w648_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w648_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w648_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w648_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w648_9 28 (by decide +kernel))
def bucket648 : List (List Int) := [w648_0,w648_1,w648_2,w648_3,w648_4,w648_5,w648_6,w648_7,w648_8,w648_9]
private theorem cov648 : dfaShardWords suffix648 6 = bucket648 := by decide +kernel
theorem close648 (v : List Int) (hv : v ∈ dfaShardWords suffix648 6) : ClosedSkeleton12 v := by
  rw [cov648] at hv
  simp only [bucket648,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k648_0
  · exact hv.symm ▸ k648_1
  · exact hv.symm ▸ k648_2
  · exact hv.symm ▸ k648_3
  · exact hv.symm ▸ k648_4
  · exact hv.symm ▸ k648_5
  · exact hv.symm ▸ k648_6
  · exact hv.symm ▸ k648_7
  · exact hv.symm ▸ k648_8
  · exact hv.symm ▸ k648_9
#print axioms close648
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix649 : List Int := [-6,-1,-1,-1,-6,-6]
private def w649_0 : List Int := [1,-6,-1,6,-1,-1,-6,-1,-1,-1,-6,-6]
private theorem k649_0 : ClosedSkeleton12 w649_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w649_1 : List Int := [1,-6,1,6,-1,-1,-6,-1,-1,-1,-6,-6]
private theorem k649_1 : ClosedSkeleton12 w649_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w649_2 : List Int := [-1,6,6,1,6,-1,-6,-1,-1,-1,-6,-6]
private theorem k649_2 : ClosedSkeleton12 w649_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w649_3 : List Int := [-1,-6,1,6,1,1,-6,-1,-1,-1,-6,-6]
private theorem k649_3 : ClosedSkeleton12 w649_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w649_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w649_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w649_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w649_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w649_3 28 (by decide +kernel))
private def w649_4 : List Int := [-1,-1,-6,-6,-6,1,-6,-1,-1,-1,-6,-6]
private theorem k649_4 : ClosedSkeleton12 w649_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w649_5 : List Int := [1,6,6,-1,6,1,-6,-1,-1,-1,-6,-6]
private theorem k649_5 : ClosedSkeleton12 w649_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w649_6 : List Int := [1,6,6,1,6,1,-6,-1,-1,-1,-6,-6]
private theorem k649_6 : ClosedSkeleton12 w649_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w649_7 : List Int := [-1,-1,6,6,6,1,-6,-1,-1,-1,-6,-6]
private theorem k649_7 : ClosedSkeleton12 w649_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w649_8 : List Int := [-1,6,-1,-1,-1,-6,-6,-1,-1,-1,-6,-6]
private theorem k649_8 : ClosedSkeleton12 w649_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w649_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w649_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w649_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w649_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w649_8 28 (by decide +kernel))
private def w649_9 : List Int := [-1,6,1,1,1,-6,-6,-1,-1,-1,-6,-6]
private theorem k649_9 : ClosedSkeleton12 w649_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket649 : List (List Int) := [w649_0,w649_1,w649_2,w649_3,w649_4,w649_5,w649_6,w649_7,w649_8,w649_9]
private theorem cov649 : dfaShardWords suffix649 6 = bucket649 := by decide +kernel
theorem close649 (v : List Int) (hv : v ∈ dfaShardWords suffix649 6) : ClosedSkeleton12 v := by
  rw [cov649] at hv
  simp only [bucket649,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k649_0
  · exact hv.symm ▸ k649_1
  · exact hv.symm ▸ k649_2
  · exact hv.symm ▸ k649_3
  · exact hv.symm ▸ k649_4
  · exact hv.symm ▸ k649_5
  · exact hv.symm ▸ k649_6
  · exact hv.symm ▸ k649_7
  · exact hv.symm ▸ k649_8
  · exact hv.symm ▸ k649_9
#print axioms close649
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix650 : List Int := [6,-1,-1,-1,-6,-6]
private def w650_0 : List Int := [1,1,6,-1,-1,-1,6,-1,-1,-1,-6,-6]
private theorem k650_0 : ClosedSkeleton12 w650_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w650_1 : List Int := [1,6,-1,-6,-1,-1,6,-1,-1,-1,-6,-6]
private theorem k650_1 : ClosedSkeleton12 w650_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w650_2 : List Int := [-1,-6,-6,1,-6,-1,6,-1,-1,-1,-6,-6]
private theorem k650_2 : ClosedSkeleton12 w650_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w650_3 : List Int := [-1,-6,-6,1,6,-1,6,-1,-1,-1,-6,-6]
private theorem k650_3 : ClosedSkeleton12 w650_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w650_4 : List Int := [1,1,6,1,1,1,6,-1,-1,-1,-6,-6]
private theorem k650_4 : ClosedSkeleton12 w650_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w650_5 : List Int := [-1,6,1,-6,1,1,6,-1,-1,-1,-6,-6]
private theorem k650_5 : ClosedSkeleton12 w650_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w650_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w650_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w650_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w650_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w650_5 28 (by decide +kernel))
private def w650_6 : List Int := [-1,6,1,6,1,1,6,-1,-1,-1,-6,-6]
private theorem k650_6 : ClosedSkeleton12 w650_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w650_7 : List Int := [1,-6,-6,-1,-6,1,6,-1,-1,-1,-6,-6]
private theorem k650_7 : ClosedSkeleton12 w650_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w650_8 : List Int := [1,-6,-6,-6,1,6,6,-1,-1,-1,-6,-6]
private theorem k650_8 : ClosedSkeleton12 w650_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w650_9 : List Int := [1,6,6,6,1,6,6,-1,-1,-1,-6,-6]
private theorem k650_9 : ClosedSkeleton12 w650_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket650 : List (List Int) := [w650_0,w650_1,w650_2,w650_3,w650_4,w650_5,w650_6,w650_7,w650_8,w650_9]
private theorem cov650 : dfaShardWords suffix650 6 = bucket650 := by decide +kernel
theorem close650 (v : List Int) (hv : v ∈ dfaShardWords suffix650 6) : ClosedSkeleton12 v := by
  rw [cov650] at hv
  simp only [bucket650,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k650_0
  · exact hv.symm ▸ k650_1
  · exact hv.symm ▸ k650_2
  · exact hv.symm ▸ k650_3
  · exact hv.symm ▸ k650_4
  · exact hv.symm ▸ k650_5
  · exact hv.symm ▸ k650_6
  · exact hv.symm ▸ k650_7
  · exact hv.symm ▸ k650_8
  · exact hv.symm ▸ k650_9
#print axioms close650
end AK3.Cost13.Batch
