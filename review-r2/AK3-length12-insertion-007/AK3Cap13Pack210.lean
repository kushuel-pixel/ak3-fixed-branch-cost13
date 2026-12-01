import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix844 : List Int := [1,6,-1,-6,1,6]
private def w844_0 : List Int := [-1,-6,1,1,1,1,1,6,-1,-6,1,6]
private theorem k844_0 : ClosedSkeleton12 w844_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w844_1 : List Int := [-6,-6,-6,-1,-6,1,1,6,-1,-6,1,6]
private theorem k844_1 : ClosedSkeleton12 w844_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w844_2 : List Int := [6,6,6,-1,-6,1,1,6,-1,-6,1,6]
private theorem k844_2 : ClosedSkeleton12 w844_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w844_3 : List Int := [-6,-1,-6,-6,-6,1,1,6,-1,-6,1,6]
private theorem k844_3 : ClosedSkeleton12 w844_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w844_4 : List Int := [-6,-1,6,6,6,1,1,6,-1,-6,1,6]
private theorem k844_4 : ClosedSkeleton12 w844_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w844_5 : List Int := [-6,1,1,6,1,-6,1,6,-1,-6,1,6]
private theorem k844_5 : ClosedSkeleton12 w844_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w844_6 : List Int := [6,-1,-6,1,-6,-6,1,6,-1,-6,1,6]
private theorem k844_6 : ClosedSkeleton12 w844_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w844_7 : List Int := [6,-1,6,1,-6,-6,1,6,-1,-6,1,6]
private theorem k844_7 : ClosedSkeleton12 w844_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w844_8 : List Int := [-6,-6,-1,-1,-1,6,1,6,-1,-6,1,6]
private theorem k844_8 : ClosedSkeleton12 w844_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w844_9 : List Int := [-6,-6,1,1,1,6,1,6,-1,-6,1,6]
private theorem k844_9 : ClosedSkeleton12 w844_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w844_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w844_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w844_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w844_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w844_9 28 (by decide +kernel))
private def w844_10 : List Int := [6,1,1,-6,1,6,1,6,-1,-6,1,6]
private theorem k844_10 : ClosedSkeleton12 w844_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w844_11 : List Int := [6,1,1,6,1,6,1,6,-1,-6,1,6]
private theorem k844_11 : ClosedSkeleton12 w844_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w844_12 : List Int := [-6,-1,6,1,6,6,1,6,-1,-6,1,6]
private theorem k844_12 : ClosedSkeleton12 w844_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket844 : List (List Int) := [w844_0,w844_1,w844_2,w844_3,w844_4,w844_5,w844_6,w844_7,w844_8,w844_9,w844_10,w844_11,w844_12]
private theorem cov844 : dfaShardWords suffix844 6 = bucket844 := by decide +kernel
theorem close844 (v : List Int) (hv : v ∈ dfaShardWords suffix844 6) : ClosedSkeleton12 v := by
  rw [cov844] at hv
  simp only [bucket844,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k844_0
  · exact hv.symm ▸ k844_1
  · exact hv.symm ▸ k844_2
  · exact hv.symm ▸ k844_3
  · exact hv.symm ▸ k844_4
  · exact hv.symm ▸ k844_5
  · exact hv.symm ▸ k844_6
  · exact hv.symm ▸ k844_7
  · exact hv.symm ▸ k844_8
  · exact hv.symm ▸ k844_9
  · exact hv.symm ▸ k844_10
  · exact hv.symm ▸ k844_11
  · exact hv.symm ▸ k844_12
#print axioms close844
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix845 : List Int := [6,6,-1,-6,1,6]
private def w845_0 : List Int := [-1,6,-1,-6,-1,-1,6,6,-1,-6,1,6]
private theorem k845_0 : ClosedSkeleton12 w845_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w845_1 : List Int := [1,6,-1,6,-1,-1,6,6,-1,-6,1,6]
private theorem k845_1 : ClosedSkeleton12 w845_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w845_2 : List Int := [-6,-6,-1,-1,-6,-1,6,6,-1,-6,1,6]
private theorem k845_2 : ClosedSkeleton12 w845_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w845_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w845_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w845_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w845_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w845_2 28 (by decide +kernel))
private def w845_3 : List Int := [1,-6,-6,1,6,-1,6,6,-1,-6,1,6]
private theorem k845_3 : ClosedSkeleton12 w845_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w845_4 : List Int := [6,-1,-1,6,6,-1,6,6,-1,-6,1,6]
private theorem k845_4 : ClosedSkeleton12 w845_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w845_5 : List Int := [1,6,1,6,1,1,6,6,-1,-6,1,6]
private theorem k845_5 : ClosedSkeleton12 w845_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w845_6 : List Int := [6,1,6,6,1,1,6,6,-1,-6,1,6]
private theorem k845_6 : ClosedSkeleton12 w845_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w845_7 : List Int := [-1,-6,-6,-1,-6,1,6,6,-1,-6,1,6]
private theorem k845_7 : ClosedSkeleton12 w845_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w845_8 : List Int := [1,-6,-6,-1,6,1,6,6,-1,-6,1,6]
private theorem k845_8 : ClosedSkeleton12 w845_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w845_9 : List Int := [-6,1,6,-1,-1,6,6,6,-1,-6,1,6]
private theorem k845_9 : ClosedSkeleton12 w845_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w845_10 : List Int := [6,6,1,6,-1,6,6,6,-1,-6,1,6]
private theorem k845_10 : ClosedSkeleton12 w845_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w845_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w845_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w845_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w845_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w845_10 28 (by decide +kernel))
private def w845_11 : List Int := [-6,1,6,1,1,6,6,6,-1,-6,1,6]
private theorem k845_11 : ClosedSkeleton12 w845_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w845_12 : List Int := [6,6,1,6,1,6,6,6,-1,-6,1,6]
private theorem k845_12 : ClosedSkeleton12 w845_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w845_13 : List Int := [1,1,-6,-1,6,6,6,6,-1,-6,1,6]
private theorem k845_13 : ClosedSkeleton12 w845_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket845 : List (List Int) := [w845_0,w845_1,w845_2,w845_3,w845_4,w845_5,w845_6,w845_7,w845_8,w845_9,w845_10,w845_11,w845_12,w845_13]
private theorem cov845 : dfaShardWords suffix845 6 = bucket845 := by decide +kernel
theorem close845 (v : List Int) (hv : v ∈ dfaShardWords suffix845 6) : ClosedSkeleton12 v := by
  rw [cov845] at hv
  simp only [bucket845,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k845_0
  · exact hv.symm ▸ k845_1
  · exact hv.symm ▸ k845_2
  · exact hv.symm ▸ k845_3
  · exact hv.symm ▸ k845_4
  · exact hv.symm ▸ k845_5
  · exact hv.symm ▸ k845_6
  · exact hv.symm ▸ k845_7
  · exact hv.symm ▸ k845_8
  · exact hv.symm ▸ k845_9
  · exact hv.symm ▸ k845_10
  · exact hv.symm ▸ k845_11
  · exact hv.symm ▸ k845_12
  · exact hv.symm ▸ k845_13
#print axioms close845
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix846 : List Int := [1,1,1,-6,1,6]
private def w846_0 : List Int := [-6,1,-6,-6,1,1,1,1,1,-6,1,6]
private theorem k846_0 : ClosedSkeleton12 w846_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w846_1 : List Int := [-1,-6,-1,6,1,1,1,1,1,-6,1,6]
private theorem k846_1 : ClosedSkeleton12 w846_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w846_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w846_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w846_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w846_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w846_1 28 (by decide +kernel))
private def w846_2 : List Int := [-6,-1,-1,-6,-6,1,1,1,1,-6,1,6]
private theorem k846_2 : ClosedSkeleton12 w846_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w846_3 : List Int := [6,6,-1,-1,6,1,1,1,1,-6,1,6]
private theorem k846_3 : ClosedSkeleton12 w846_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w846_4 : List Int := [-1,6,6,-1,6,1,1,1,1,-6,1,6]
private theorem k846_4 : ClosedSkeleton12 w846_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w846_5 : List Int := [-6,-6,1,-6,-1,-6,1,1,1,-6,1,6]
private theorem k846_5 : ClosedSkeleton12 w846_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w846_6 : List Int := [6,1,-6,1,1,-6,1,1,1,-6,1,6]
private theorem k846_6 : ClosedSkeleton12 w846_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w846_7 : List Int := [1,1,-6,-1,-6,-6,1,1,1,-6,1,6]
private theorem k846_7 : ClosedSkeleton12 w846_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w846_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w846_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w846_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w846_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w846_7 28 (by decide +kernel))
private def w846_8 : List Int := [-1,-1,-1,-6,1,6,1,1,1,-6,1,6]
private theorem k846_8 : ClosedSkeleton12 w846_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w846_8 4 (by decide +kernel))
  · rw [h]
    right; left
    change testPairs (readPairs w846_8 10 gates3 roots3) links3 = false
    have hp : readPairs w846_8 10 gates3 roots3 = [(code 8,code 28),(code 33,code 51),(code 22,code 26),(code 25,code 12),(code 11,code 31),(code 50,code 53),(code 53,code 37),(code 14,code 22),(code 5,code 48),(code 36,code 3),(code 41,code 25),(code 46,code 47),(code 47,code 6),(code 55,code 5),(code 51,code 34),(code 31,code 27),(code 59,code 36),(code 32,code 8)] := by decide +kernel
    rw [hp] <;> decide +kernel
  · rw [h]
    exact Or.inl (rejects_sound w846_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w846_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w846_8 28 (by decide +kernel))
private def w846_9 : List Int := [1,1,1,-6,1,6,1,1,1,-6,1,6]
private theorem k846_9 : ClosedSkeleton12 w846_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w846_10 : List Int := [-6,1,6,6,6,6,1,1,1,-6,1,6]
private theorem k846_10 : ClosedSkeleton12 w846_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket846 : List (List Int) := [w846_0,w846_1,w846_2,w846_3,w846_4,w846_5,w846_6,w846_7,w846_8,w846_9,w846_10]
private theorem cov846 : dfaShardWords suffix846 6 = bucket846 := by decide +kernel
theorem close846 (v : List Int) (hv : v ∈ dfaShardWords suffix846 6) : ClosedSkeleton12 v := by
  rw [cov846] at hv
  simp only [bucket846,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k846_0
  · exact hv.symm ▸ k846_1
  · exact hv.symm ▸ k846_2
  · exact hv.symm ▸ k846_3
  · exact hv.symm ▸ k846_4
  · exact hv.symm ▸ k846_5
  · exact hv.symm ▸ k846_6
  · exact hv.symm ▸ k846_7
  · exact hv.symm ▸ k846_8
  · exact hv.symm ▸ k846_9
  · exact hv.symm ▸ k846_10
#print axioms close846
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix847 : List Int := [-6,1,1,-6,1,6]
private def w847_0 : List Int := [6,-1,-6,-1,-6,-1,-6,1,1,-6,1,6]
private theorem k847_0 : ClosedSkeleton12 w847_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w847_1 : List Int := [6,-1,6,-1,-6,-1,-6,1,1,-6,1,6]
private theorem k847_1 : ClosedSkeleton12 w847_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w847_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w847_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w847_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w847_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w847_1 28 (by decide +kernel))
private def w847_2 : List Int := [1,6,-1,-1,6,-1,-6,1,1,-6,1,6]
private theorem k847_2 : ClosedSkeleton12 w847_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w847_3 : List Int := [-6,-6,1,6,6,-1,-6,1,1,-6,1,6]
private theorem k847_3 : ClosedSkeleton12 w847_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w847_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w847_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w847_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w847_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w847_3 28 (by decide +kernel))
private def w847_4 : List Int := [6,-1,-1,-6,1,1,-6,1,1,-6,1,6]
private theorem k847_4 : ClosedSkeleton12 w847_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w847_5 : List Int := [-6,-1,-6,-1,-6,1,-6,1,1,-6,1,6]
private theorem k847_5 : ClosedSkeleton12 w847_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w847_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w847_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w847_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w847_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w847_5 28 (by decide +kernel))
private def w847_6 : List Int := [-1,6,1,1,-6,1,-6,1,1,-6,1,6]
private theorem k847_6 : ClosedSkeleton12 w847_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w847_7 : List Int := [1,6,1,1,6,1,-6,1,1,-6,1,6]
private theorem k847_7 : ClosedSkeleton12 w847_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w847_8 : List Int := [6,1,6,1,6,1,-6,1,1,-6,1,6]
private theorem k847_8 : ClosedSkeleton12 w847_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w847_9 : List Int := [-6,1,1,1,1,-6,-6,1,1,-6,1,6]
private theorem k847_9 : ClosedSkeleton12 w847_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w847_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w847_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w847_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w847_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w847_9 28 (by decide +kernel))
private def w847_10 : List Int := [1,1,-6,1,1,-6,-6,1,1,-6,1,6]
private theorem k847_10 : ClosedSkeleton12 w847_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket847 : List (List Int) := [w847_0,w847_1,w847_2,w847_3,w847_4,w847_5,w847_6,w847_7,w847_8,w847_9,w847_10]
private theorem cov847 : dfaShardWords suffix847 6 = bucket847 := by decide +kernel
theorem close847 (v : List Int) (hv : v ∈ dfaShardWords suffix847 6) : ClosedSkeleton12 v := by
  rw [cov847] at hv
  simp only [bucket847,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k847_0
  · exact hv.symm ▸ k847_1
  · exact hv.symm ▸ k847_2
  · exact hv.symm ▸ k847_3
  · exact hv.symm ▸ k847_4
  · exact hv.symm ▸ k847_5
  · exact hv.symm ▸ k847_6
  · exact hv.symm ▸ k847_7
  · exact hv.symm ▸ k847_8
  · exact hv.symm ▸ k847_9
  · exact hv.symm ▸ k847_10
#print axioms close847
end AK3.Cost13.Batch
