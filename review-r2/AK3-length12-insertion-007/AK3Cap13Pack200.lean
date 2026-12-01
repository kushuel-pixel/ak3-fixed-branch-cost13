import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix804 : List Int := [1,1,6,6,-1,6]
private def w804_0 : List Int := [-6,1,1,6,1,1,1,1,6,6,-1,6]
private theorem k804_0 : ClosedSkeleton12 w804_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w804_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w804_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w804_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w804_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w804_0 28 (by decide +kernel))
private def w804_1 : List Int := [6,-1,-6,1,-6,1,1,1,6,6,-1,6]
private theorem k804_1 : ClosedSkeleton12 w804_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w804_2 : List Int := [6,-1,6,1,-6,1,1,1,6,6,-1,6]
private theorem k804_2 : ClosedSkeleton12 w804_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w804_3 : List Int := [-1,-6,-1,-1,6,1,1,1,6,6,-1,6]
private theorem k804_3 : ClosedSkeleton12 w804_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w804_4 : List Int := [6,1,-6,-6,-1,-6,1,1,6,6,-1,6]
private theorem k804_4 : ClosedSkeleton12 w804_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w804_5 : List Int := [-1,6,-1,6,1,-6,1,1,6,6,-1,6]
private theorem k804_5 : ClosedSkeleton12 w804_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w804_6 : List Int := [1,6,6,-1,-6,-6,1,1,6,6,-1,6]
private theorem k804_6 : ClosedSkeleton12 w804_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w804_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w804_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w804_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w804_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w804_6 28 (by decide +kernel))
private def w804_7 : List Int := [1,6,6,1,-6,-6,1,1,6,6,-1,6]
private theorem k804_7 : ClosedSkeleton12 w804_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w804_8 : List Int := [-1,-1,-6,-1,-1,6,1,1,6,6,-1,6]
private theorem k804_8 : ClosedSkeleton12 w804_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w804_9 : List Int := [-1,-1,-6,1,1,6,1,1,6,6,-1,6]
private theorem k804_9 : ClosedSkeleton12 w804_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket804 : List (List Int) := [w804_0,w804_1,w804_2,w804_3,w804_4,w804_5,w804_6,w804_7,w804_8,w804_9]
private theorem cov804 : dfaShardWords suffix804 6 = bucket804 := by decide +kernel
theorem close804 (v : List Int) (hv : v ∈ dfaShardWords suffix804 6) : ClosedSkeleton12 v := by
  rw [cov804] at hv
  simp only [bucket804,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k804_0
  · exact hv.symm ▸ k804_1
  · exact hv.symm ▸ k804_2
  · exact hv.symm ▸ k804_3
  · exact hv.symm ▸ k804_4
  · exact hv.symm ▸ k804_5
  · exact hv.symm ▸ k804_6
  · exact hv.symm ▸ k804_7
  · exact hv.symm ▸ k804_8
  · exact hv.symm ▸ k804_9
#print axioms close804
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix805 : List Int := [-6,1,6,6,-1,6]
private def w805_0 : List Int := [-6,-1,-6,-1,-1,-1,-6,1,6,6,-1,6]
private theorem k805_0 : ClosedSkeleton12 w805_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w805_1 : List Int := [1,1,6,1,-6,-1,-6,1,6,6,-1,6]
private theorem k805_1 : ClosedSkeleton12 w805_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w805_2 : List Int := [-1,6,1,-6,-6,-1,-6,1,6,6,-1,6]
private theorem k805_2 : ClosedSkeleton12 w805_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w805_3 : List Int := [1,1,6,1,6,-1,-6,1,6,6,-1,6]
private theorem k805_3 : ClosedSkeleton12 w805_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w805_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w805_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w805_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w805_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w805_3 28 (by decide +kernel))
private def w805_4 : List Int := [-1,6,1,6,6,-1,-6,1,6,6,-1,6]
private theorem k805_4 : ClosedSkeleton12 w805_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w805_5 : List Int := [-6,-1,-6,1,1,1,-6,1,6,6,-1,6]
private theorem k805_5 : ClosedSkeleton12 w805_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w805_6 : List Int := [-1,-1,6,-1,-6,1,-6,1,6,6,-1,6]
private theorem k805_6 : ClosedSkeleton12 w805_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w805_7 : List Int := [1,6,-1,6,6,1,-6,1,6,6,-1,6]
private theorem k805_7 : ClosedSkeleton12 w805_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w805_8 : List Int := [-6,-6,-6,-6,-1,-6,-6,1,6,6,-1,6]
private theorem k805_8 : ClosedSkeleton12 w805_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w805_9 : List Int := [-1,-6,-6,-6,-6,-6,-6,1,6,6,-1,6]
private theorem k805_9 : ClosedSkeleton12 w805_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket805 : List (List Int) := [w805_0,w805_1,w805_2,w805_3,w805_4,w805_5,w805_6,w805_7,w805_8,w805_9]
private theorem cov805 : dfaShardWords suffix805 6 = bucket805 := by decide +kernel
theorem close805 (v : List Int) (hv : v ∈ dfaShardWords suffix805 6) : ClosedSkeleton12 v := by
  rw [cov805] at hv
  simp only [bucket805,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k805_0
  · exact hv.symm ▸ k805_1
  · exact hv.symm ▸ k805_2
  · exact hv.symm ▸ k805_3
  · exact hv.symm ▸ k805_4
  · exact hv.symm ▸ k805_5
  · exact hv.symm ▸ k805_6
  · exact hv.symm ▸ k805_7
  · exact hv.symm ▸ k805_8
  · exact hv.symm ▸ k805_9
#print axioms close805
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix806 : List Int := [6,1,6,6,-1,6]
private def w806_0 : List Int := [6,-1,-1,-1,6,-1,6,1,6,6,-1,6]
private theorem k806_0 : ClosedSkeleton12 w806_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w806_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w806_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w806_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w806_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w806_0 28 (by decide +kernel))
private def w806_1 : List Int := [6,1,1,1,6,-1,6,1,6,6,-1,6]
private theorem k806_1 : ClosedSkeleton12 w806_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w806_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w806_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w806_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w806_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w806_1 28 (by decide +kernel))
private def w806_2 : List Int := [-1,-1,-1,-6,1,1,6,1,6,6,-1,6]
private theorem k806_2 : ClosedSkeleton12 w806_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w806_3 : List Int := [1,1,1,-6,1,1,6,1,6,6,-1,6]
private theorem k806_3 : ClosedSkeleton12 w806_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w806_4 : List Int := [-6,1,-6,-6,-6,1,6,1,6,6,-1,6]
private theorem k806_4 : ClosedSkeleton12 w806_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w806_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w806_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w806_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w806_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w806_4 28 (by decide +kernel))
private def w806_5 : List Int := [-6,1,6,6,6,1,6,1,6,6,-1,6]
private theorem k806_5 : ClosedSkeleton12 w806_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w806_6 : List Int := [6,6,-1,6,6,6,6,1,6,6,-1,6]
private theorem k806_6 : ClosedSkeleton12 w806_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w806_7 : List Int := [-1,6,6,6,6,6,6,1,6,6,-1,6]
private theorem k806_7 : ClosedSkeleton12 w806_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket806 : List (List Int) := [w806_0,w806_1,w806_2,w806_3,w806_4,w806_5,w806_6,w806_7]
private theorem cov806 : dfaShardWords suffix806 6 = bucket806 := by decide +kernel
theorem close806 (v : List Int) (hv : v ∈ dfaShardWords suffix806 6) : ClosedSkeleton12 v := by
  rw [cov806] at hv
  simp only [bucket806,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k806_0
  · exact hv.symm ▸ k806_1
  · exact hv.symm ▸ k806_2
  · exact hv.symm ▸ k806_3
  · exact hv.symm ▸ k806_4
  · exact hv.symm ▸ k806_5
  · exact hv.symm ▸ k806_6
  · exact hv.symm ▸ k806_7
#print axioms close806
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix807 : List Int := [-1,6,6,6,-1,6]
private def w807_0 : List Int := [-6,-1,-1,-1,-1,-1,-1,6,6,6,-1,6]
private theorem k807_0 : ClosedSkeleton12 w807_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w807_1 : List Int := [-1,-1,-1,-1,-6,-1,-1,6,6,6,-1,6]
private theorem k807_1 : ClosedSkeleton12 w807_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w807_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w807_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w807_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w807_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w807_1 28 (by decide +kernel))
private def w807_2 : List Int := [-6,1,6,-1,-1,-6,-1,6,6,6,-1,6]
private theorem k807_2 : ClosedSkeleton12 w807_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w807_3 : List Int := [6,6,1,6,-1,-6,-1,6,6,6,-1,6]
private theorem k807_3 : ClosedSkeleton12 w807_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w807_4 : List Int := [-6,1,6,1,1,-6,-1,6,6,6,-1,6]
private theorem k807_4 : ClosedSkeleton12 w807_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w807_5 : List Int := [6,6,1,6,1,-6,-1,6,6,6,-1,6]
private theorem k807_5 : ClosedSkeleton12 w807_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w807_6 : List Int := [-1,-6,-1,-6,-6,-6,-1,6,6,6,-1,6]
private theorem k807_6 : ClosedSkeleton12 w807_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w807_7 : List Int := [-6,-6,1,-6,-1,6,-1,6,6,6,-1,6]
private theorem k807_7 : ClosedSkeleton12 w807_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w807_8 : List Int := [6,1,-6,1,1,6,-1,6,6,6,-1,6]
private theorem k807_8 : ClosedSkeleton12 w807_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w807_9 : List Int := [-1,-6,-1,6,6,6,-1,6,6,6,-1,6]
private theorem k807_9 : ClosedSkeleton12 w807_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w807_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w807_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w807_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w807_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w807_9 28 (by decide +kernel))
def bucket807 : List (List Int) := [w807_0,w807_1,w807_2,w807_3,w807_4,w807_5,w807_6,w807_7,w807_8,w807_9]
private theorem cov807 : dfaShardWords suffix807 6 = bucket807 := by decide +kernel
theorem close807 (v : List Int) (hv : v ∈ dfaShardWords suffix807 6) : ClosedSkeleton12 v := by
  rw [cov807] at hv
  simp only [bucket807,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k807_0
  · exact hv.symm ▸ k807_1
  · exact hv.symm ▸ k807_2
  · exact hv.symm ▸ k807_3
  · exact hv.symm ▸ k807_4
  · exact hv.symm ▸ k807_5
  · exact hv.symm ▸ k807_6
  · exact hv.symm ▸ k807_7
  · exact hv.symm ▸ k807_8
  · exact hv.symm ▸ k807_9
#print axioms close807
end AK3.Cost13.Batch
