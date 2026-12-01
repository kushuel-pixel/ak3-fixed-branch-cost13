import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix319 : List Int := [-6,1,6,6,1,1]
private def w319_0 : List Int := [1,6,1,-6,-1,-1,-6,1,6,6,1,1]
private theorem k319_0 : ClosedSkeleton12 w319_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w319_1 : List Int := [-1,6,6,1,-6,-1,-6,1,6,6,1,1]
private theorem k319_1 : ClosedSkeleton12 w319_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w319_2 : List Int := [-6,-6,-6,-6,-6,-1,-6,1,6,6,1,1]
private theorem k319_2 : ClosedSkeleton12 w319_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w319_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w319_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w319_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w319_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w319_2 28 (by decide +kernel))
private def w319_3 : List Int := [6,1,1,1,1,1,-6,1,6,6,1,1]
private theorem k319_3 : ClosedSkeleton12 w319_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w319_4 : List Int := [-1,-6,1,-6,1,1,-6,1,6,6,1,1]
private theorem k319_4 : ClosedSkeleton12 w319_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w319_5 : List Int := [1,-6,-6,1,-6,1,-6,1,6,6,1,1]
private theorem k319_5 : ClosedSkeleton12 w319_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w319_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w319_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w319_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w319_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w319_5 28 (by decide +kernel))
private def w319_6 : List Int := [-1,-1,-1,6,-1,-6,-6,1,6,6,1,1]
private theorem k319_6 : ClosedSkeleton12 w319_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w319_7 : List Int := [1,1,1,6,-1,-6,-6,1,6,6,1,1]
private theorem k319_7 : ClosedSkeleton12 w319_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w319_8 : List Int := [6,-1,-6,-6,-6,-6,-6,1,6,6,1,1]
private theorem k319_8 : ClosedSkeleton12 w319_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w319_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w319_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w319_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w319_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w319_8 28 (by decide +kernel))
def bucket319 : List (List Int) := [w319_0,w319_1,w319_2,w319_3,w319_4,w319_5,w319_6,w319_7,w319_8]
private theorem cov319 : dfaShardWords suffix319 6 = bucket319 := by decide +kernel
theorem close319 (v : List Int) (hv : v ∈ dfaShardWords suffix319 6) : ClosedSkeleton12 v := by
  rw [cov319] at hv
  simp only [bucket319,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k319_0
  · exact hv.symm ▸ k319_1
  · exact hv.symm ▸ k319_2
  · exact hv.symm ▸ k319_3
  · exact hv.symm ▸ k319_4
  · exact hv.symm ▸ k319_5
  · exact hv.symm ▸ k319_6
  · exact hv.symm ▸ k319_7
  · exact hv.symm ▸ k319_8
#print axioms close319
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix320 : List Int := [6,1,6,6,1,1]
private def w320_0 : List Int := [1,6,1,-6,-1,-1,6,1,6,6,1,1]
private theorem k320_0 : ClosedSkeleton12 w320_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w320_1 : List Int := [-1,6,6,1,-6,-1,6,1,6,6,1,1]
private theorem k320_1 : ClosedSkeleton12 w320_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w320_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w320_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w320_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w320_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w320_1 28 (by decide +kernel))
private def w320_2 : List Int := [-6,-6,-6,-6,-6,-1,6,1,6,6,1,1]
private theorem k320_2 : ClosedSkeleton12 w320_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w320_3 : List Int := [6,1,1,1,1,1,6,1,6,6,1,1]
private theorem k320_3 : ClosedSkeleton12 w320_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w320_4 : List Int := [-1,-6,1,-6,1,1,6,1,6,6,1,1]
private theorem k320_4 : ClosedSkeleton12 w320_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w320_5 : List Int := [1,-6,-6,1,-6,1,6,1,6,6,1,1]
private theorem k320_5 : ClosedSkeleton12 w320_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w320_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w320_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w320_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w320_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w320_5 28 (by decide +kernel))
private def w320_6 : List Int := [-1,-1,-1,6,-1,6,6,1,6,6,1,1]
private theorem k320_6 : ClosedSkeleton12 w320_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w320_7 : List Int := [1,1,1,6,-1,6,6,1,6,6,1,1]
private theorem k320_7 : ClosedSkeleton12 w320_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w320_8 : List Int := [6,-1,6,6,6,6,6,1,6,6,1,1]
private theorem k320_8 : ClosedSkeleton12 w320_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket320 : List (List Int) := [w320_0,w320_1,w320_2,w320_3,w320_4,w320_5,w320_6,w320_7,w320_8]
private theorem cov320 : dfaShardWords suffix320 6 = bucket320 := by decide +kernel
theorem close320 (v : List Int) (hv : v ∈ dfaShardWords suffix320 6) : ClosedSkeleton12 v := by
  rw [cov320] at hv
  simp only [bucket320,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k320_0
  · exact hv.symm ▸ k320_1
  · exact hv.symm ▸ k320_2
  · exact hv.symm ▸ k320_3
  · exact hv.symm ▸ k320_4
  · exact hv.symm ▸ k320_5
  · exact hv.symm ▸ k320_6
  · exact hv.symm ▸ k320_7
  · exact hv.symm ▸ k320_8
#print axioms close320
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix321 : List Int := [-1,6,6,6,1,1]
private def w321_0 : List Int := [6,6,-1,-6,-6,-1,-1,6,6,6,1,1]
private theorem k321_0 : ClosedSkeleton12 w321_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w321_1 : List Int := [6,1,-6,-6,-1,-6,-1,6,6,6,1,1]
private theorem k321_1 : ClosedSkeleton12 w321_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w321_2 : List Int := [-1,6,-1,6,1,-6,-1,6,6,6,1,1]
private theorem k321_2 : ClosedSkeleton12 w321_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w321_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w321_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w321_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w321_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w321_2 28 (by decide +kernel))
private def w321_3 : List Int := [1,6,6,-1,-6,-6,-1,6,6,6,1,1]
private theorem k321_3 : ClosedSkeleton12 w321_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w321_4 : List Int := [1,6,6,1,-6,-6,-1,6,6,6,1,1]
private theorem k321_4 : ClosedSkeleton12 w321_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w321_5 : List Int := [-1,-1,-6,-1,-1,6,-1,6,6,6,1,1]
private theorem k321_5 : ClosedSkeleton12 w321_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w321_5 4 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w321_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w321_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w321_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w321_5 28 gates3 roots3) links3 (by decide +kernel)))
private def w321_6 : List Int := [-1,-1,-6,1,1,6,-1,6,6,6,1,1]
private theorem k321_6 : ClosedSkeleton12 w321_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket321 : List (List Int) := [w321_0,w321_1,w321_2,w321_3,w321_4,w321_5,w321_6]
private theorem cov321 : dfaShardWords suffix321 6 = bucket321 := by decide +kernel
theorem close321 (v : List Int) (hv : v ∈ dfaShardWords suffix321 6) : ClosedSkeleton12 v := by
  rw [cov321] at hv
  simp only [bucket321,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k321_0
  · exact hv.symm ▸ k321_1
  · exact hv.symm ▸ k321_2
  · exact hv.symm ▸ k321_3
  · exact hv.symm ▸ k321_4
  · exact hv.symm ▸ k321_5
  · exact hv.symm ▸ k321_6
#print axioms close321
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix322 : List Int := [1,6,6,6,1,1]
private def w322_0 : List Int := [6,1,6,-1,-6,1,1,6,6,6,1,1]
private theorem k322_0 : ClosedSkeleton12 w322_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w322_1 : List Int := [1,-6,-1,-1,6,1,1,6,6,6,1,1]
private theorem k322_1 : ClosedSkeleton12 w322_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w322_2 : List Int := [1,-6,1,1,6,1,1,6,6,6,1,1]
private theorem k322_2 : ClosedSkeleton12 w322_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w322_3 : List Int := [-1,6,1,-6,-1,-6,1,6,6,6,1,1]
private theorem k322_3 : ClosedSkeleton12 w322_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w322_4 : List Int := [-1,6,1,6,-1,-6,1,6,6,6,1,1]
private theorem k322_4 : ClosedSkeleton12 w322_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w322_5 : List Int := [1,6,-1,-6,1,-6,1,6,6,6,1,1]
private theorem k322_5 : ClosedSkeleton12 w322_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w322_6 : List Int := [6,6,1,1,-6,-6,1,6,6,6,1,1]
private theorem k322_6 : ClosedSkeleton12 w322_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w322_7 : List Int := [-6,-1,-1,-1,-1,6,1,6,6,6,1,1]
private theorem k322_7 : ClosedSkeleton12 w322_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket322 : List (List Int) := [w322_0,w322_1,w322_2,w322_3,w322_4,w322_5,w322_6,w322_7]
private theorem cov322 : dfaShardWords suffix322 6 = bucket322 := by decide +kernel
theorem close322 (v : List Int) (hv : v ∈ dfaShardWords suffix322 6) : ClosedSkeleton12 v := by
  rw [cov322] at hv
  simp only [bucket322,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k322_0
  · exact hv.symm ▸ k322_1
  · exact hv.symm ▸ k322_2
  · exact hv.symm ▸ k322_3
  · exact hv.symm ▸ k322_4
  · exact hv.symm ▸ k322_5
  · exact hv.symm ▸ k322_6
  · exact hv.symm ▸ k322_7
#print axioms close322
end AK3.Cost13.Batch
