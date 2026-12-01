import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix788 : List Int := [-6,-6,-1,6,-1,6]
private def w788_0 : List Int := [-1,-6,-1,-6,-1,-1,-6,-6,-1,6,-1,6]
private theorem k788_0 : ClosedSkeleton12 w788_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w788_1 : List Int := [-6,1,6,6,-1,-1,-6,-6,-1,6,-1,6]
private theorem k788_1 : ClosedSkeleton12 w788_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w788_2 : List Int := [-1,-6,-6,-1,-6,-1,-6,-6,-1,6,-1,6]
private theorem k788_2 : ClosedSkeleton12 w788_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w788_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w788_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w788_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w788_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w788_2 28 (by decide +kernel))
private def w788_3 : List Int := [1,-6,-6,-1,6,-1,-6,-6,-1,6,-1,6]
private theorem k788_3 : ClosedSkeleton12 w788_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w788_4 : List Int := [-1,6,-1,-6,1,1,-6,-6,-1,6,-1,6]
private theorem k788_4 : ClosedSkeleton12 w788_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w788_5 : List Int := [1,6,-1,6,1,1,-6,-6,-1,6,-1,6]
private theorem k788_5 : ClosedSkeleton12 w788_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w788_6 : List Int := [6,6,-1,-1,-6,1,-6,-6,-1,6,-1,6]
private theorem k788_6 : ClosedSkeleton12 w788_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w788_7 : List Int := [-1,6,6,-1,-6,1,-6,-6,-1,6,-1,6]
private theorem k788_7 : ClosedSkeleton12 w788_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w788_8 : List Int := [-6,-1,-1,6,6,1,-6,-6,-1,6,-1,6]
private theorem k788_8 : ClosedSkeleton12 w788_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w788_9 : List Int := [-6,-6,-1,-6,-1,-6,-6,-6,-1,6,-1,6]
private theorem k788_9 : ClosedSkeleton12 w788_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w788_10 : List Int := [-6,-6,-1,6,-1,-6,-6,-6,-1,6,-1,6]
private theorem k788_10 : ClosedSkeleton12 w788_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w788_11 : List Int := [6,-1,-6,1,1,-6,-6,-6,-1,6,-1,6]
private theorem k788_11 : ClosedSkeleton12 w788_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w788_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w788_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w788_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w788_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w788_11 28 (by decide +kernel))
private def w788_12 : List Int := [6,-1,6,1,1,-6,-6,-6,-1,6,-1,6]
private theorem k788_12 : ClosedSkeleton12 w788_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w788_13 : List Int := [-1,-1,-1,6,1,-6,-6,-6,-1,6,-1,6]
private theorem k788_13 : ClosedSkeleton12 w788_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w788_14 : List Int := [1,1,1,6,1,-6,-6,-6,-1,6,-1,6]
private theorem k788_14 : ClosedSkeleton12 w788_14 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w788_14 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w788_14 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w788_14 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w788_14 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w788_14 28 (by decide +kernel))
private def w788_15 : List Int := [-1,-1,6,1,-6,-6,-6,-6,-1,6,-1,6]
private theorem k788_15 : ClosedSkeleton12 w788_15 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w788_15 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w788_15 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w788_15 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w788_15 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w788_15 28 (by decide +kernel))
private def w788_16 : List Int := [6,1,-6,-6,-6,-6,-6,-6,-1,6,-1,6]
private theorem k788_16 : ClosedSkeleton12 w788_16 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket788 : List (List Int) := [w788_0,w788_1,w788_2,w788_3,w788_4,w788_5,w788_6,w788_7,w788_8,w788_9,w788_10,w788_11,w788_12,w788_13,w788_14,w788_15,w788_16]
private theorem cov788 : dfaShardWords suffix788 6 = bucket788 := by decide +kernel
theorem close788 (v : List Int) (hv : v ∈ dfaShardWords suffix788 6) : ClosedSkeleton12 v := by
  rw [cov788] at hv
  simp only [bucket788,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k788_0
  · exact hv.symm ▸ k788_1
  · exact hv.symm ▸ k788_2
  · exact hv.symm ▸ k788_3
  · exact hv.symm ▸ k788_4
  · exact hv.symm ▸ k788_5
  · exact hv.symm ▸ k788_6
  · exact hv.symm ▸ k788_7
  · exact hv.symm ▸ k788_8
  · exact hv.symm ▸ k788_9
  · exact hv.symm ▸ k788_10
  · exact hv.symm ▸ k788_11
  · exact hv.symm ▸ k788_12
  · exact hv.symm ▸ k788_13
  · exact hv.symm ▸ k788_14
  · exact hv.symm ▸ k788_15
  · exact hv.symm ▸ k788_16
#print axioms close788
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix789 : List Int := [-1,6,-1,6,-1,6]
private def w789_0 : List Int := [-6,-6,1,-6,-1,-1,-1,6,-1,6,-1,6]
private theorem k789_0 : ClosedSkeleton12 w789_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w789_1 : List Int := [1,1,-6,-1,-6,-1,-1,6,-1,6,-1,6]
private theorem k789_1 : ClosedSkeleton12 w789_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w789_2 : List Int := [-1,-6,-1,6,6,-1,-1,6,-1,6,-1,6]
private theorem k789_2 : ClosedSkeleton12 w789_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w789_3 : List Int := [-6,1,1,-6,-1,-6,-1,6,-1,6,-1,6]
private theorem k789_3 : ClosedSkeleton12 w789_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w789_4 : List Int := [1,1,-6,-6,-1,-6,-1,6,-1,6,-1,6]
private theorem k789_4 : ClosedSkeleton12 w789_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w789_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w789_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w789_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w789_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w789_4 28 (by decide +kernel))
private def w789_5 : List Int := [-1,-6,-6,1,1,-6,-1,6,-1,6,-1,6]
private theorem k789_5 : ClosedSkeleton12 w789_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w789_6 : List Int := [1,6,1,1,-6,-6,-1,6,-1,6,-1,6]
private theorem k789_6 : ClosedSkeleton12 w789_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w789_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w789_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w789_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w789_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w789_6 28 (by decide +kernel))
private def w789_7 : List Int := [6,1,6,1,-6,-6,-1,6,-1,6,-1,6]
private theorem k789_7 : ClosedSkeleton12 w789_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w789_7 4 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    right; left
    change testPairs (readPairs w789_7 10 gates3 roots3) links3 = false
    have hp : readPairs w789_7 10 gates3 roots3 = [(code 50,code 30),(code 14,code 43),(code 57,code 27),(code 36,code 26),(code 6,code 40),(code 11,code 59),(code 46,code 13),(code 55,code 30),(code 23,code 12),(code 31,code 48),(code 28,code 7),(code 41,code 11),(code 32,code 43),(code 33,code 13),(code 44,code 3),(code 25,code 34),(code 37,code 1),(code 59,code 41)] := by decide +kernel
    rw [hp] <;> decide +kernel
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w789_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w789_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w789_7 28 (by decide +kernel))
private def w789_8 : List Int := [-1,-1,-6,-6,-1,6,-1,6,-1,6,-1,6]
private theorem k789_8 : ClosedSkeleton12 w789_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w789_9 : List Int := [1,-6,-6,1,1,6,-1,6,-1,6,-1,6]
private theorem k789_9 : ClosedSkeleton12 w789_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w789_10 : List Int := [6,-1,-1,6,1,6,-1,6,-1,6,-1,6]
private theorem k789_10 : ClosedSkeleton12 w789_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w789_11 : List Int := [-6,-1,-6,-1,6,6,-1,6,-1,6,-1,6]
private theorem k789_11 : ClosedSkeleton12 w789_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w789_12 : List Int := [-1,6,1,1,6,6,-1,6,-1,6,-1,6]
private theorem k789_12 : ClosedSkeleton12 w789_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket789 : List (List Int) := [w789_0,w789_1,w789_2,w789_3,w789_4,w789_5,w789_6,w789_7,w789_8,w789_9,w789_10,w789_11,w789_12]
private theorem cov789 : dfaShardWords suffix789 6 = bucket789 := by decide +kernel
theorem close789 (v : List Int) (hv : v ∈ dfaShardWords suffix789 6) : ClosedSkeleton12 v := by
  rw [cov789] at hv
  simp only [bucket789,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k789_0
  · exact hv.symm ▸ k789_1
  · exact hv.symm ▸ k789_2
  · exact hv.symm ▸ k789_3
  · exact hv.symm ▸ k789_4
  · exact hv.symm ▸ k789_5
  · exact hv.symm ▸ k789_6
  · exact hv.symm ▸ k789_7
  · exact hv.symm ▸ k789_8
  · exact hv.symm ▸ k789_9
  · exact hv.symm ▸ k789_10
  · exact hv.symm ▸ k789_11
  · exact hv.symm ▸ k789_12
#print axioms close789
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix790 : List Int := [1,6,-1,6,-1,6]
private def w790_0 : List Int := [-6,1,-6,1,1,1,1,6,-1,6,-1,6]
private theorem k790_0 : ClosedSkeleton12 w790_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w790_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w790_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w790_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w790_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w790_0 28 (by decide +kernel))
private def w790_1 : List Int := [-6,-6,1,-6,1,1,1,6,-1,6,-1,6]
private theorem k790_1 : ClosedSkeleton12 w790_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w790_2 : List Int := [1,1,6,-1,-6,1,1,6,-1,6,-1,6]
private theorem k790_2 : ClosedSkeleton12 w790_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w790_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w790_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w790_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w790_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w790_2 28 (by decide +kernel))
private def w790_3 : List Int := [1,6,-1,-6,-6,1,1,6,-1,6,-1,6]
private theorem k790_3 : ClosedSkeleton12 w790_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w790_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w790_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w790_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w790_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w790_3 28 (by decide +kernel))
private def w790_4 : List Int := [-1,-1,6,-1,6,1,1,6,-1,6,-1,6]
private theorem k790_4 : ClosedSkeleton12 w790_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w790_5 : List Int := [-1,6,-1,6,6,1,1,6,-1,6,-1,6]
private theorem k790_5 : ClosedSkeleton12 w790_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w790_6 : List Int := [1,1,6,6,-1,-6,1,6,-1,6,-1,6]
private theorem k790_6 : ClosedSkeleton12 w790_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w790_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w790_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w790_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w790_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w790_6 28 (by decide +kernel))
private def w790_7 : List Int := [-1,6,6,1,1,-6,1,6,-1,6,-1,6]
private theorem k790_7 : ClosedSkeleton12 w790_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w790_8 : List Int := [-6,-6,-6,-6,1,-6,1,6,-1,6,-1,6]
private theorem k790_8 : ClosedSkeleton12 w790_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w790_9 : List Int := [-6,1,6,-1,-6,-6,1,6,-1,6,-1,6]
private theorem k790_9 : ClosedSkeleton12 w790_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w790_10 : List Int := [-6,1,6,1,-6,-6,1,6,-1,6,-1,6]
private theorem k790_10 : ClosedSkeleton12 w790_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w790_11 : List Int := [-6,-1,-1,6,-1,6,1,6,-1,6,-1,6]
private theorem k790_11 : ClosedSkeleton12 w790_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w790_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w790_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w790_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w790_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w790_11 28 (by decide +kernel))
private def w790_12 : List Int := [-6,-1,-1,6,1,6,1,6,-1,6,-1,6]
private theorem k790_12 : ClosedSkeleton12 w790_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w790_13 : List Int := [-1,-6,1,1,6,6,1,6,-1,6,-1,6]
private theorem k790_13 : ClosedSkeleton12 w790_13 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w790_13 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w790_13 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w790_13 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w790_13 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w790_13 28 (by decide +kernel))
def bucket790 : List (List Int) := [w790_0,w790_1,w790_2,w790_3,w790_4,w790_5,w790_6,w790_7,w790_8,w790_9,w790_10,w790_11,w790_12,w790_13]
private theorem cov790 : dfaShardWords suffix790 6 = bucket790 := by decide +kernel
theorem close790 (v : List Int) (hv : v ∈ dfaShardWords suffix790 6) : ClosedSkeleton12 v := by
  rw [cov790] at hv
  simp only [bucket790,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k790_0
  · exact hv.symm ▸ k790_1
  · exact hv.symm ▸ k790_2
  · exact hv.symm ▸ k790_3
  · exact hv.symm ▸ k790_4
  · exact hv.symm ▸ k790_5
  · exact hv.symm ▸ k790_6
  · exact hv.symm ▸ k790_7
  · exact hv.symm ▸ k790_8
  · exact hv.symm ▸ k790_9
  · exact hv.symm ▸ k790_10
  · exact hv.symm ▸ k790_11
  · exact hv.symm ▸ k790_12
  · exact hv.symm ▸ k790_13
#print axioms close790
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix791 : List Int := [6,6,-1,6,-1,6]
private def w791_0 : List Int := [1,-6,-1,-6,-1,-1,6,6,-1,6,-1,6]
private theorem k791_0 : ClosedSkeleton12 w791_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w791_1 : List Int := [1,-6,1,-6,-1,-1,6,6,-1,6,-1,6]
private theorem k791_1 : ClosedSkeleton12 w791_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w791_2 : List Int := [-1,-6,-6,-1,6,-1,6,6,-1,6,-1,6]
private theorem k791_2 : ClosedSkeleton12 w791_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w791_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w791_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w791_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w791_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w791_2 28 (by decide +kernel))
private def w791_3 : List Int := [-1,6,-1,6,1,1,6,6,-1,6,-1,6]
private theorem k791_3 : ClosedSkeleton12 w791_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w791_4 : List Int := [1,6,6,-1,-6,1,6,6,-1,6,-1,6]
private theorem k791_4 : ClosedSkeleton12 w791_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w791_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w791_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w791_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w791_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w791_4 28 gates3 roots3) links3 (by decide +kernel)))
private def w791_5 : List Int := [1,6,6,1,-6,1,6,6,-1,6,-1,6]
private theorem k791_5 : ClosedSkeleton12 w791_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w791_6 : List Int := [1,1,1,1,6,1,6,6,-1,6,-1,6]
private theorem k791_6 : ClosedSkeleton12 w791_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w791_7 : List Int := [-6,-6,-1,-6,-1,6,6,6,-1,6,-1,6]
private theorem k791_7 : ClosedSkeleton12 w791_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w791_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w791_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w791_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w791_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w791_7 28 (by decide +kernel))
private def w791_8 : List Int := [-6,-6,-1,6,-1,6,6,6,-1,6,-1,6]
private theorem k791_8 : ClosedSkeleton12 w791_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w791_9 : List Int := [6,-1,-6,1,1,6,6,6,-1,6,-1,6]
private theorem k791_9 : ClosedSkeleton12 w791_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w791_10 : List Int := [6,-1,6,1,1,6,6,6,-1,6,-1,6]
private theorem k791_10 : ClosedSkeleton12 w791_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w791_11 : List Int := [-1,-1,-1,6,1,6,6,6,-1,6,-1,6]
private theorem k791_11 : ClosedSkeleton12 w791_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w791_12 : List Int := [1,1,1,6,1,6,6,6,-1,6,-1,6]
private theorem k791_12 : ClosedSkeleton12 w791_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w791_13 : List Int := [1,6,1,6,6,6,6,6,-1,6,-1,6]
private theorem k791_13 : ClosedSkeleton12 w791_13 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w791_13 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w791_13 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w791_13 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w791_13 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w791_13 28 (by decide +kernel))
private def w791_14 : List Int := [6,1,6,6,6,6,6,6,-1,6,-1,6]
private theorem k791_14 : ClosedSkeleton12 w791_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket791 : List (List Int) := [w791_0,w791_1,w791_2,w791_3,w791_4,w791_5,w791_6,w791_7,w791_8,w791_9,w791_10,w791_11,w791_12,w791_13,w791_14]
private theorem cov791 : dfaShardWords suffix791 6 = bucket791 := by decide +kernel
theorem close791 (v : List Int) (hv : v ∈ dfaShardWords suffix791 6) : ClosedSkeleton12 v := by
  rw [cov791] at hv
  simp only [bucket791,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k791_0
  · exact hv.symm ▸ k791_1
  · exact hv.symm ▸ k791_2
  · exact hv.symm ▸ k791_3
  · exact hv.symm ▸ k791_4
  · exact hv.symm ▸ k791_5
  · exact hv.symm ▸ k791_6
  · exact hv.symm ▸ k791_7
  · exact hv.symm ▸ k791_8
  · exact hv.symm ▸ k791_9
  · exact hv.symm ▸ k791_10
  · exact hv.symm ▸ k791_11
  · exact hv.symm ▸ k791_12
  · exact hv.symm ▸ k791_13
  · exact hv.symm ▸ k791_14
#print axioms close791
end AK3.Cost13.Batch
