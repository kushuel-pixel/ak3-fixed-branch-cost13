import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix603 : List Int := [1,1,1,-6,1,-6]
private def w603_0 : List Int := [1,-6,-1,-6,1,1,1,1,1,-6,1,-6]
private theorem k603_0 : ClosedSkeleton12 w603_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w603_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w603_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w603_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w603_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w603_0 28 (by decide +kernel))
private def w603_1 : List Int := [1,-6,1,-6,1,1,1,1,1,-6,1,-6]
private theorem k603_1 : ClosedSkeleton12 w603_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w603_2 : List Int := [6,-1,-1,-6,-6,1,1,1,1,-6,1,-6]
private theorem k603_2 : ClosedSkeleton12 w603_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w603_3 : List Int := [-6,-6,-1,-1,6,1,1,1,1,-6,1,-6]
private theorem k603_3 : ClosedSkeleton12 w603_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w603_4 : List Int := [6,1,-6,-1,-1,-6,1,1,1,-6,1,-6]
private theorem k603_4 : ClosedSkeleton12 w603_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w603_5 : List Int := [6,6,1,-6,-1,-6,1,1,1,-6,1,-6]
private theorem k603_5 : ClosedSkeleton12 w603_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w603_6 : List Int := [-6,1,-6,1,1,-6,1,1,1,-6,1,-6]
private theorem k603_6 : ClosedSkeleton12 w603_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w603_7 : List Int := [-6,-6,1,-6,1,-6,1,1,1,-6,1,-6]
private theorem k603_7 : ClosedSkeleton12 w603_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w603_8 : List Int := [1,1,6,-1,-6,-6,1,1,1,-6,1,-6]
private theorem k603_8 : ClosedSkeleton12 w603_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w603_9 : List Int := [1,6,-1,-6,-6,-6,1,1,1,-6,1,-6]
private theorem k603_9 : ClosedSkeleton12 w603_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w603_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w603_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w603_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w603_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w603_9 28 (by decide +kernel))
private def w603_10 : List Int := [6,6,-1,-6,-1,6,1,1,1,-6,1,-6]
private theorem k603_10 : ClosedSkeleton12 w603_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w603_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w603_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w603_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w603_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w603_10 28 (by decide +kernel))
private def w603_11 : List Int := [-6,-1,-6,1,1,6,1,1,1,-6,1,-6]
private theorem k603_11 : ClosedSkeleton12 w603_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w603_12 : List Int := [1,6,-1,6,6,6,1,1,1,-6,1,-6]
private theorem k603_12 : ClosedSkeleton12 w603_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket603 : List (List Int) := [w603_0,w603_1,w603_2,w603_3,w603_4,w603_5,w603_6,w603_7,w603_8,w603_9,w603_10,w603_11,w603_12]
private theorem cov603 : dfaShardWords suffix603 6 = bucket603 := by decide +kernel
theorem close603 (v : List Int) (hv : v ∈ dfaShardWords suffix603 6) : ClosedSkeleton12 v := by
  rw [cov603] at hv
  simp only [bucket603,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k603_0
  · exact hv.symm ▸ k603_1
  · exact hv.symm ▸ k603_2
  · exact hv.symm ▸ k603_3
  · exact hv.symm ▸ k603_4
  · exact hv.symm ▸ k603_5
  · exact hv.symm ▸ k603_6
  · exact hv.symm ▸ k603_7
  · exact hv.symm ▸ k603_8
  · exact hv.symm ▸ k603_9
  · exact hv.symm ▸ k603_10
  · exact hv.symm ▸ k603_11
  · exact hv.symm ▸ k603_12
#print axioms close603
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix604 : List Int := [-6,1,1,-6,1,-6]
private def w604_0 : List Int := [1,6,6,-1,-1,-1,-6,1,1,-6,1,-6]
private theorem k604_0 : ClosedSkeleton12 w604_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w604_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w604_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w604_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w604_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w604_0 28 (by decide +kernel))
private def w604_1 : List Int := [-1,-1,6,6,-1,-1,-6,1,1,-6,1,-6]
private theorem k604_1 : ClosedSkeleton12 w604_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w604_2 : List Int := [-6,-1,6,-1,-6,-1,-6,1,1,-6,1,-6]
private theorem k604_2 : ClosedSkeleton12 w604_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w604_3 : List Int := [1,-6,-6,-6,-6,-1,-6,1,1,-6,1,-6]
private theorem k604_3 : ClosedSkeleton12 w604_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w604_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w604_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w604_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w604_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w604_3 28 (by decide +kernel))
private def w604_4 : List Int := [6,1,6,-1,6,-1,-6,1,1,-6,1,-6]
private theorem k604_4 : ClosedSkeleton12 w604_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w604_5 : List Int := [1,6,6,1,1,1,-6,1,1,-6,1,-6]
private theorem k604_5 : ClosedSkeleton12 w604_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w604_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w604_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w604_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w604_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w604_5 28 (by decide +kernel))
private def w604_6 : List Int := [-1,-1,6,6,1,1,-6,1,1,-6,1,-6]
private theorem k604_6 : ClosedSkeleton12 w604_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w604_7 : List Int := [-6,-1,6,-1,-6,1,-6,1,1,-6,1,-6]
private theorem k604_7 : ClosedSkeleton12 w604_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w604_8 : List Int := [1,-6,-6,-6,-6,1,-6,1,1,-6,1,-6]
private theorem k604_8 : ClosedSkeleton12 w604_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w604_9 : List Int := [6,1,6,-1,6,1,-6,1,1,-6,1,-6]
private theorem k604_9 : ClosedSkeleton12 w604_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w604_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w604_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w604_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w604_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w604_9 28 (by decide +kernel))
private def w604_10 : List Int := [-6,-6,-6,-1,-1,-6,-6,1,1,-6,1,-6]
private theorem k604_10 : ClosedSkeleton12 w604_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w604_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w604_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w604_10 16 (by decide +kernel))
  · rw [h]
    right; left
    change testPairs (readPairs w604_10 22 gates3 roots3) links3 = false
    have hp : readPairs w604_10 22 gates3 roots3 = [(code 26,code 20),(code 12,code 43),(code 50,code 12),(code 32,code 0),(code 19,code 40),(code 9,code 51),(code 48,code 56),(code 3,code 30),(code 46,code 3),(code 50,code 0),(code 4,code 7),(code 29,code 22),(code 34,code 45),(code 27,code 13),(code 32,code 27),(code 46,code 0),(code 39,code 1),(code 49,code 5)] := by decide +kernel
    rw [hp] <;> decide +kernel
  · rw [h]
    exact Or.inl (rejects_sound w604_10 28 (by decide +kernel))
private def w604_11 : List Int := [6,6,6,-1,-1,-6,-6,1,1,-6,1,-6]
private theorem k604_11 : ClosedSkeleton12 w604_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w604_12 : List Int := [-6,-1,-6,-6,-1,-6,-6,1,1,-6,1,-6]
private theorem k604_12 : ClosedSkeleton12 w604_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w604_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w604_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w604_12 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w604_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w604_12 28 (by decide +kernel))
private def w604_13 : List Int := [-1,-6,1,6,1,-6,-6,1,1,-6,1,-6]
private theorem k604_13 : ClosedSkeleton12 w604_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w604_14 : List Int := [-1,-1,-6,-6,-6,-6,-6,1,1,-6,1,-6]
private theorem k604_14 : ClosedSkeleton12 w604_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket604 : List (List Int) := [w604_0,w604_1,w604_2,w604_3,w604_4,w604_5,w604_6,w604_7,w604_8,w604_9,w604_10,w604_11,w604_12,w604_13,w604_14]
private theorem cov604 : dfaShardWords suffix604 6 = bucket604 := by decide +kernel
theorem close604 (v : List Int) (hv : v ∈ dfaShardWords suffix604 6) : ClosedSkeleton12 v := by
  rw [cov604] at hv
  simp only [bucket604,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k604_0
  · exact hv.symm ▸ k604_1
  · exact hv.symm ▸ k604_2
  · exact hv.symm ▸ k604_3
  · exact hv.symm ▸ k604_4
  · exact hv.symm ▸ k604_5
  · exact hv.symm ▸ k604_6
  · exact hv.symm ▸ k604_7
  · exact hv.symm ▸ k604_8
  · exact hv.symm ▸ k604_9
  · exact hv.symm ▸ k604_10
  · exact hv.symm ▸ k604_11
  · exact hv.symm ▸ k604_12
  · exact hv.symm ▸ k604_13
  · exact hv.symm ▸ k604_14
#print axioms close604
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix605 : List Int := [6,1,1,-6,1,-6]
private def w605_0 : List Int := [6,6,-1,-6,-6,-1,6,1,1,-6,1,-6]
private theorem k605_0 : ClosedSkeleton12 w605_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w605_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w605_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w605_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w605_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w605_0 28 (by decide +kernel))
private def w605_1 : List Int := [-6,1,1,6,1,1,6,1,1,-6,1,-6]
private theorem k605_1 : ClosedSkeleton12 w605_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w605_2 : List Int := [6,-1,-6,1,-6,1,6,1,1,-6,1,-6]
private theorem k605_2 : ClosedSkeleton12 w605_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w605_3 : List Int := [6,-1,6,1,-6,1,6,1,1,-6,1,-6]
private theorem k605_3 : ClosedSkeleton12 w605_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w605_4 : List Int := [-1,-6,-1,-1,6,1,6,1,1,-6,1,-6]
private theorem k605_4 : ClosedSkeleton12 w605_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w605_5 : List Int := [-1,-1,-6,-1,-1,6,6,1,1,-6,1,-6]
private theorem k605_5 : ClosedSkeleton12 w605_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w605_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w605_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w605_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w605_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w605_5 28 (by decide +kernel))
private def w605_6 : List Int := [-1,-1,-6,1,1,6,6,1,1,-6,1,-6]
private theorem k605_6 : ClosedSkeleton12 w605_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w605_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w605_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w605_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w605_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w605_6 28 (by decide +kernel))
def bucket605 : List (List Int) := [w605_0,w605_1,w605_2,w605_3,w605_4,w605_5,w605_6]
private theorem cov605 : dfaShardWords suffix605 6 = bucket605 := by decide +kernel
theorem close605 (v : List Int) (hv : v ∈ dfaShardWords suffix605 6) : ClosedSkeleton12 v := by
  rw [cov605] at hv
  simp only [bucket605,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k605_0
  · exact hv.symm ▸ k605_1
  · exact hv.symm ▸ k605_2
  · exact hv.symm ▸ k605_3
  · exact hv.symm ▸ k605_4
  · exact hv.symm ▸ k605_5
  · exact hv.symm ▸ k605_6
#print axioms close605
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix606 : List Int := [-1,-6,1,-6,1,-6]
private def w606_0 : List Int := [-6,-6,1,-6,-1,-1,-1,-6,1,-6,1,-6]
private theorem k606_0 : ClosedSkeleton12 w606_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w606_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w606_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w606_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w606_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w606_0 28 (by decide +kernel))
private def w606_1 : List Int := [1,1,-6,-1,-6,-1,-1,-6,1,-6,1,-6]
private theorem k606_1 : ClosedSkeleton12 w606_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w606_2 : List Int := [-1,-6,-1,6,6,-1,-1,-6,1,-6,1,-6]
private theorem k606_2 : ClosedSkeleton12 w606_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w606_3 : List Int := [-6,1,1,-6,-1,-6,-1,-6,1,-6,1,-6]
private theorem k606_3 : ClosedSkeleton12 w606_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w606_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w606_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w606_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w606_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w606_3 28 (by decide +kernel))
private def w606_4 : List Int := [1,1,-6,-6,-1,-6,-1,-6,1,-6,1,-6]
private theorem k606_4 : ClosedSkeleton12 w606_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w606_5 : List Int := [-1,-6,-6,1,1,-6,-1,-6,1,-6,1,-6]
private theorem k606_5 : ClosedSkeleton12 w606_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w606_6 : List Int := [1,6,1,1,-6,-6,-1,-6,1,-6,1,-6]
private theorem k606_6 : ClosedSkeleton12 w606_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w606_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w606_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w606_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w606_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w606_6 28 gates3 roots3) links3 (by decide +kernel)))
private def w606_7 : List Int := [6,1,6,1,-6,-6,-1,-6,1,-6,1,-6]
private theorem k606_7 : ClosedSkeleton12 w606_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w606_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w606_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w606_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w606_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w606_7 28 (by decide +kernel))
private def w606_8 : List Int := [-1,-1,-6,-6,-1,6,-1,-6,1,-6,1,-6]
private theorem k606_8 : ClosedSkeleton12 w606_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w606_9 : List Int := [1,-6,-6,1,1,6,-1,-6,1,-6,1,-6]
private theorem k606_9 : ClosedSkeleton12 w606_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w606_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w606_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w606_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w606_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w606_9 28 (by decide +kernel))
private def w606_10 : List Int := [6,-1,-1,6,1,6,-1,-6,1,-6,1,-6]
private theorem k606_10 : ClosedSkeleton12 w606_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w606_11 : List Int := [-6,-1,-6,-1,6,6,-1,-6,1,-6,1,-6]
private theorem k606_11 : ClosedSkeleton12 w606_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w606_12 : List Int := [-1,6,1,1,6,6,-1,-6,1,-6,1,-6]
private theorem k606_12 : ClosedSkeleton12 w606_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket606 : List (List Int) := [w606_0,w606_1,w606_2,w606_3,w606_4,w606_5,w606_6,w606_7,w606_8,w606_9,w606_10,w606_11,w606_12]
private theorem cov606 : dfaShardWords suffix606 6 = bucket606 := by decide +kernel
theorem close606 (v : List Int) (hv : v ∈ dfaShardWords suffix606 6) : ClosedSkeleton12 v := by
  rw [cov606] at hv
  simp only [bucket606,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k606_0
  · exact hv.symm ▸ k606_1
  · exact hv.symm ▸ k606_2
  · exact hv.symm ▸ k606_3
  · exact hv.symm ▸ k606_4
  · exact hv.symm ▸ k606_5
  · exact hv.symm ▸ k606_6
  · exact hv.symm ▸ k606_7
  · exact hv.symm ▸ k606_8
  · exact hv.symm ▸ k606_9
  · exact hv.symm ▸ k606_10
  · exact hv.symm ▸ k606_11
  · exact hv.symm ▸ k606_12
#print axioms close606
end AK3.Cost13.Batch
