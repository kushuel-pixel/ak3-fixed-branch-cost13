import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix503 : List Int := [-6,-6,-6,-1,-1,-6]
private def w503_0 : List Int := [-1,6,-1,-1,-1,-1,-6,-6,-6,-1,-1,-6]
private theorem k503_0 : ClosedSkeleton12 w503_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w503_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w503_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w503_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w503_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w503_0 28 (by decide +kernel))
private def w503_1 : List Int := [-6,-6,-6,-1,6,-1,-6,-6,-6,-1,-1,-6]
private theorem k503_1 : ClosedSkeleton12 w503_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w503_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w503_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w503_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w503_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w503_1 28 (by decide +kernel))
private def w503_2 : List Int := [6,6,6,-1,6,-1,-6,-6,-6,-1,-1,-6]
private theorem k503_2 : ClosedSkeleton12 w503_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w503_3 : List Int := [6,6,-1,-6,1,1,-6,-6,-6,-1,-1,-6]
private theorem k503_3 : ClosedSkeleton12 w503_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w503_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w503_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w503_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w503_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w503_3 28 (by decide +kernel))
private def w503_4 : List Int := [1,1,6,1,-6,1,-6,-6,-6,-1,-1,-6]
private theorem k503_4 : ClosedSkeleton12 w503_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w503_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w503_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w503_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w503_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w503_4 28 (by decide +kernel))
private def w503_5 : List Int := [-1,6,1,-6,-6,1,-6,-6,-6,-1,-1,-6]
private theorem k503_5 : ClosedSkeleton12 w503_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w503_6 : List Int := [1,1,6,1,6,1,-6,-6,-6,-1,-1,-6]
private theorem k503_6 : ClosedSkeleton12 w503_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w503_7 : List Int := [-1,6,1,6,6,1,-6,-6,-6,-1,-1,-6]
private theorem k503_7 : ClosedSkeleton12 w503_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w503_8 : List Int := [-1,-1,-6,-6,-1,-6,-6,-6,-6,-1,-1,-6]
private theorem k503_8 : ClosedSkeleton12 w503_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w503_9 : List Int := [1,-6,-6,1,1,-6,-6,-6,-6,-1,-1,-6]
private theorem k503_9 : ClosedSkeleton12 w503_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w503_10 : List Int := [6,-1,-1,6,1,-6,-6,-6,-6,-1,-1,-6]
private theorem k503_10 : ClosedSkeleton12 w503_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w503_11 : List Int := [-6,1,-6,-1,-6,-6,-6,-6,-6,-1,-1,-6]
private theorem k503_11 : ClosedSkeleton12 w503_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w503_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w503_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w503_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w503_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w503_11 28 (by decide +kernel))
private def w503_12 : List Int := [6,1,-6,1,-6,-6,-6,-6,-6,-1,-1,-6]
private theorem k503_12 : ClosedSkeleton12 w503_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket503 : List (List Int) := [w503_0,w503_1,w503_2,w503_3,w503_4,w503_5,w503_6,w503_7,w503_8,w503_9,w503_10,w503_11,w503_12]
private theorem cov503 : dfaShardWords suffix503 6 = bucket503 := by decide +kernel
theorem close503 (v : List Int) (hv : v ∈ dfaShardWords suffix503 6) : ClosedSkeleton12 v := by
  rw [cov503] at hv
  simp only [bucket503,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k503_0
  · exact hv.symm ▸ k503_1
  · exact hv.symm ▸ k503_2
  · exact hv.symm ▸ k503_3
  · exact hv.symm ▸ k503_4
  · exact hv.symm ▸ k503_5
  · exact hv.symm ▸ k503_6
  · exact hv.symm ▸ k503_7
  · exact hv.symm ▸ k503_8
  · exact hv.symm ▸ k503_9
  · exact hv.symm ▸ k503_10
  · exact hv.symm ▸ k503_11
  · exact hv.symm ▸ k503_12
#print axioms close503
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix504 : List Int := [-1,-1,6,-1,-1,-6]
private def w504_0 : List Int := [6,1,-6,-1,-1,-1,-1,-1,6,-1,-1,-6]
private theorem k504_0 : ClosedSkeleton12 w504_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w504_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w504_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w504_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w504_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w504_0 28 (by decide +kernel))
private def w504_1 : List Int := [6,6,1,-6,-1,-1,-1,-1,6,-1,-1,-6]
private theorem k504_1 : ClosedSkeleton12 w504_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w504_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w504_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w504_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w504_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w504_1 28 (by decide +kernel))
private def w504_2 : List Int := [1,1,6,-1,-6,-1,-1,-1,6,-1,-1,-6]
private theorem k504_2 : ClosedSkeleton12 w504_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w504_3 : List Int := [1,6,-1,-6,-6,-1,-1,-1,6,-1,-1,-6]
private theorem k504_3 : ClosedSkeleton12 w504_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w504_4 : List Int := [-1,-1,6,-1,6,-1,-1,-1,6,-1,-1,-6]
private theorem k504_4 : ClosedSkeleton12 w504_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w504_5 : List Int := [-1,6,-1,6,6,-1,-1,-1,6,-1,-1,-6]
private theorem k504_5 : ClosedSkeleton12 w504_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w504_6 : List Int := [6,1,1,-6,-1,-6,-1,-1,6,-1,-1,-6]
private theorem k504_6 : ClosedSkeleton12 w504_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w504_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w504_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w504_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w504_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w504_6 28 (by decide +kernel))
private def w504_7 : List Int := [6,1,1,6,-1,-6,-1,-1,6,-1,-1,-6]
private theorem k504_7 : ClosedSkeleton12 w504_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w504_8 : List Int := [6,6,6,6,1,-6,-1,-1,6,-1,-1,-6]
private theorem k504_8 : ClosedSkeleton12 w504_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w504_9 : List Int := [1,6,-1,-1,-6,-6,-1,-1,6,-1,-1,-6]
private theorem k504_9 : ClosedSkeleton12 w504_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w504_10 : List Int := [1,-6,-6,-1,-1,6,-1,-1,6,-1,-1,-6]
private theorem k504_10 : ClosedSkeleton12 w504_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w504_11 : List Int := [-1,-1,-6,-6,1,6,-1,-1,6,-1,-1,-6]
private theorem k504_11 : ClosedSkeleton12 w504_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w504_12 : List Int := [6,-1,-6,-1,6,6,-1,-1,6,-1,-1,-6]
private theorem k504_12 : ClosedSkeleton12 w504_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w504_13 : List Int := [6,-1,6,-1,6,6,-1,-1,6,-1,-1,-6]
private theorem k504_13 : ClosedSkeleton12 w504_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket504 : List (List Int) := [w504_0,w504_1,w504_2,w504_3,w504_4,w504_5,w504_6,w504_7,w504_8,w504_9,w504_10,w504_11,w504_12,w504_13]
private theorem cov504 : dfaShardWords suffix504 6 = bucket504 := by decide +kernel
theorem close504 (v : List Int) (hv : v ∈ dfaShardWords suffix504 6) : ClosedSkeleton12 v := by
  rw [cov504] at hv
  simp only [bucket504,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k504_0
  · exact hv.symm ▸ k504_1
  · exact hv.symm ▸ k504_2
  · exact hv.symm ▸ k504_3
  · exact hv.symm ▸ k504_4
  · exact hv.symm ▸ k504_5
  · exact hv.symm ▸ k504_6
  · exact hv.symm ▸ k504_7
  · exact hv.symm ▸ k504_8
  · exact hv.symm ▸ k504_9
  · exact hv.symm ▸ k504_10
  · exact hv.symm ▸ k504_11
  · exact hv.symm ▸ k504_12
  · exact hv.symm ▸ k504_13
#print axioms close504
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix505 : List Int := [-6,-1,6,-1,-1,-6]
private def w505_0 : List Int := [-6,-1,-1,-1,-1,-1,-6,-1,6,-1,-1,-6]
private theorem k505_0 : ClosedSkeleton12 w505_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w505_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w505_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w505_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w505_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w505_0 28 (by decide +kernel))
private def w505_1 : List Int := [-1,-1,-1,-1,-6,-1,-6,-1,6,-1,-1,-6]
private theorem k505_1 : ClosedSkeleton12 w505_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w505_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w505_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w505_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w505_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w505_1 28 (by decide +kernel))
private def w505_2 : List Int := [6,6,6,6,6,1,-6,-1,6,-1,-1,-6]
private theorem k505_2 : ClosedSkeleton12 w505_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w505_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w505_2 10 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w505_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w505_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w505_2 28 (by decide +kernel))
private def w505_3 : List Int := [-6,1,6,-1,-1,-6,-6,-1,6,-1,-1,-6]
private theorem k505_3 : ClosedSkeleton12 w505_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w505_4 : List Int := [6,6,1,6,-1,-6,-6,-1,6,-1,-1,-6]
private theorem k505_4 : ClosedSkeleton12 w505_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w505_5 : List Int := [-6,1,6,1,1,-6,-6,-1,6,-1,-1,-6]
private theorem k505_5 : ClosedSkeleton12 w505_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w505_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w505_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w505_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w505_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w505_5 28 (by decide +kernel))
private def w505_6 : List Int := [6,6,1,6,1,-6,-6,-1,6,-1,-1,-6]
private theorem k505_6 : ClosedSkeleton12 w505_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w505_7 : List Int := [-1,-6,-1,-6,-6,-6,-6,-1,6,-1,-1,-6]
private theorem k505_7 : ClosedSkeleton12 w505_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket505 : List (List Int) := [w505_0,w505_1,w505_2,w505_3,w505_4,w505_5,w505_6,w505_7]
private theorem cov505 : dfaShardWords suffix505 6 = bucket505 := by decide +kernel
theorem close505 (v : List Int) (hv : v ∈ dfaShardWords suffix505 6) : ClosedSkeleton12 v := by
  rw [cov505] at hv
  simp only [bucket505,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k505_0
  · exact hv.symm ▸ k505_1
  · exact hv.symm ▸ k505_2
  · exact hv.symm ▸ k505_3
  · exact hv.symm ▸ k505_4
  · exact hv.symm ▸ k505_5
  · exact hv.symm ▸ k505_6
  · exact hv.symm ▸ k505_7
#print axioms close505
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix506 : List Int := [6,-1,6,-1,-1,-6]
private def w506_0 : List Int := [-6,1,-6,-6,-1,-1,6,-1,6,-1,-1,-6]
private theorem k506_0 : ClosedSkeleton12 w506_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w506_1 : List Int := [-1,-6,-1,6,-1,-1,6,-1,6,-1,-1,-6]
private theorem k506_1 : ClosedSkeleton12 w506_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w506_2 : List Int := [-6,-1,-1,-6,-6,-1,6,-1,6,-1,-1,-6]
private theorem k506_2 : ClosedSkeleton12 w506_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w506_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w506_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w506_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w506_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w506_2 28 (by decide +kernel))
private def w506_3 : List Int := [6,6,-1,-1,6,-1,6,-1,6,-1,-1,-6]
private theorem k506_3 : ClosedSkeleton12 w506_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w506_4 : List Int := [-1,6,6,-1,6,-1,6,-1,6,-1,-1,-6]
private theorem k506_4 : ClosedSkeleton12 w506_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w506_5 : List Int := [-6,1,-6,-6,1,1,6,-1,6,-1,-1,-6]
private theorem k506_5 : ClosedSkeleton12 w506_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w506_6 : List Int := [-1,-6,-1,6,1,1,6,-1,6,-1,-1,-6]
private theorem k506_6 : ClosedSkeleton12 w506_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w506_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w506_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w506_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w506_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w506_6 28 (by decide +kernel))
private def w506_7 : List Int := [-6,-1,-1,-6,-6,1,6,-1,6,-1,-1,-6]
private theorem k506_7 : ClosedSkeleton12 w506_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w506_8 : List Int := [6,6,-1,-1,6,1,6,-1,6,-1,-1,-6]
private theorem k506_8 : ClosedSkeleton12 w506_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w506_9 : List Int := [-1,6,6,-1,6,1,6,-1,6,-1,-1,-6]
private theorem k506_9 : ClosedSkeleton12 w506_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w506_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w506_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w506_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w506_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w506_9 28 (by decide +kernel))
private def w506_10 : List Int := [-1,-1,-1,-6,1,6,6,-1,6,-1,-1,-6]
private theorem k506_10 : ClosedSkeleton12 w506_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w506_11 : List Int := [1,1,1,-6,1,6,6,-1,6,-1,-1,-6]
private theorem k506_11 : ClosedSkeleton12 w506_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w506_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w506_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w506_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w506_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w506_11 28 (by decide +kernel))
private def w506_12 : List Int := [-6,1,6,6,6,6,6,-1,6,-1,-1,-6]
private theorem k506_12 : ClosedSkeleton12 w506_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket506 : List (List Int) := [w506_0,w506_1,w506_2,w506_3,w506_4,w506_5,w506_6,w506_7,w506_8,w506_9,w506_10,w506_11,w506_12]
private theorem cov506 : dfaShardWords suffix506 6 = bucket506 := by decide +kernel
theorem close506 (v : List Int) (hv : v ∈ dfaShardWords suffix506 6) : ClosedSkeleton12 v := by
  rw [cov506] at hv
  simp only [bucket506,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k506_0
  · exact hv.symm ▸ k506_1
  · exact hv.symm ▸ k506_2
  · exact hv.symm ▸ k506_3
  · exact hv.symm ▸ k506_4
  · exact hv.symm ▸ k506_5
  · exact hv.symm ▸ k506_6
  · exact hv.symm ▸ k506_7
  · exact hv.symm ▸ k506_8
  · exact hv.symm ▸ k506_9
  · exact hv.symm ▸ k506_10
  · exact hv.symm ▸ k506_11
  · exact hv.symm ▸ k506_12
#print axioms close506
end AK3.Cost13.Batch
