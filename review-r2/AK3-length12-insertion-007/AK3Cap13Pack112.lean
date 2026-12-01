import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix451 : List Int := [-6,-1,6,1,6,1]
private def w451_0 : List Int := [6,1,-6,-1,-1,-1,-6,-1,6,1,6,1]
private theorem k451_0 : ClosedSkeleton12 w451_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w451_1 : List Int := [6,6,1,-6,-1,-1,-6,-1,6,1,6,1]
private theorem k451_1 : ClosedSkeleton12 w451_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w451_2 : List Int := [1,1,6,-1,-6,-1,-6,-1,6,1,6,1]
private theorem k451_2 : ClosedSkeleton12 w451_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w451_3 : List Int := [1,6,-1,-6,-6,-1,-6,-1,6,1,6,1]
private theorem k451_3 : ClosedSkeleton12 w451_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w451_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w451_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w451_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w451_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w451_3 28 (by decide +kernel))
private def w451_4 : List Int := [-1,-1,6,-1,6,-1,-6,-1,6,1,6,1]
private theorem k451_4 : ClosedSkeleton12 w451_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w451_5 : List Int := [-1,6,-1,6,6,-1,-6,-1,6,1,6,1]
private theorem k451_5 : ClosedSkeleton12 w451_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w451_6 : List Int := [6,1,-6,1,1,1,-6,-1,6,1,6,1]
private theorem k451_6 : ClosedSkeleton12 w451_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w451_7 : List Int := [1,1,-6,-1,-6,1,-6,-1,6,1,6,1]
private theorem k451_7 : ClosedSkeleton12 w451_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w451_8 : List Int := [-1,-6,-1,6,6,1,-6,-1,6,1,6,1]
private theorem k451_8 : ClosedSkeleton12 w451_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w451_9 : List Int := [6,1,1,-6,-1,-6,-6,-1,6,1,6,1]
private theorem k451_9 : ClosedSkeleton12 w451_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w451_10 : List Int := [6,1,1,6,-1,-6,-6,-1,6,1,6,1]
private theorem k451_10 : ClosedSkeleton12 w451_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w451_11 : List Int := [6,6,6,6,1,-6,-6,-1,6,1,6,1]
private theorem k451_11 : ClosedSkeleton12 w451_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w451_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w451_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w451_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w451_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w451_11 28 (by decide +kernel))
private def w451_12 : List Int := [1,6,-1,-1,-6,-6,-6,-1,6,1,6,1]
private theorem k451_12 : ClosedSkeleton12 w451_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket451 : List (List Int) := [w451_0,w451_1,w451_2,w451_3,w451_4,w451_5,w451_6,w451_7,w451_8,w451_9,w451_10,w451_11,w451_12]
private theorem cov451 : dfaShardWords suffix451 6 = bucket451 := by decide +kernel
theorem close451 (v : List Int) (hv : v ∈ dfaShardWords suffix451 6) : ClosedSkeleton12 v := by
  rw [cov451] at hv
  simp only [bucket451,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k451_0
  · exact hv.symm ▸ k451_1
  · exact hv.symm ▸ k451_2
  · exact hv.symm ▸ k451_3
  · exact hv.symm ▸ k451_4
  · exact hv.symm ▸ k451_5
  · exact hv.symm ▸ k451_6
  · exact hv.symm ▸ k451_7
  · exact hv.symm ▸ k451_8
  · exact hv.symm ▸ k451_9
  · exact hv.symm ▸ k451_10
  · exact hv.symm ▸ k451_11
  · exact hv.symm ▸ k451_12
#print axioms close451
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix452 : List Int := [6,-1,6,1,6,1]
private def w452_0 : List Int := [-1,-1,-1,6,-1,-1,6,-1,6,1,6,1]
private theorem k452_0 : ClosedSkeleton12 w452_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w452_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w452_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w452_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w452_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w452_0 28 (by decide +kernel))
private def w452_1 : List Int := [1,1,1,6,-1,-1,6,-1,6,1,6,1]
private theorem k452_1 : ClosedSkeleton12 w452_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w452_2 : List Int := [6,-1,-6,-6,-6,-1,6,-1,6,1,6,1]
private theorem k452_2 : ClosedSkeleton12 w452_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w452_3 : List Int := [6,-1,6,6,6,-1,6,-1,6,1,6,1]
private theorem k452_3 : ClosedSkeleton12 w452_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w452_4 : List Int := [-6,-6,-1,-6,1,1,6,-1,6,1,6,1]
private theorem k452_4 : ClosedSkeleton12 w452_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w452_5 : List Int := [-6,-6,-1,6,1,1,6,-1,6,1,6,1]
private theorem k452_5 : ClosedSkeleton12 w452_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w452_6 : List Int := [-6,-1,-1,-1,-6,1,6,-1,6,1,6,1]
private theorem k452_6 : ClosedSkeleton12 w452_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w452_7 : List Int := [-6,1,1,1,-6,1,6,-1,6,1,6,1]
private theorem k452_7 : ClosedSkeleton12 w452_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w452_8 : List Int := [1,1,-6,1,-6,1,6,-1,6,1,6,1]
private theorem k452_8 : ClosedSkeleton12 w452_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w452_9 : List Int := [-1,-6,1,6,6,1,6,-1,6,1,6,1]
private theorem k452_9 : ClosedSkeleton12 w452_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w452_10 : List Int := [-6,-1,-1,-6,1,6,6,-1,6,1,6,1]
private theorem k452_10 : ClosedSkeleton12 w452_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w452_11 : List Int := [1,6,-1,-1,6,6,6,-1,6,1,6,1]
private theorem k452_11 : ClosedSkeleton12 w452_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w452_12 : List Int := [-6,-6,1,6,6,6,6,-1,6,1,6,1]
private theorem k452_12 : ClosedSkeleton12 w452_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket452 : List (List Int) := [w452_0,w452_1,w452_2,w452_3,w452_4,w452_5,w452_6,w452_7,w452_8,w452_9,w452_10,w452_11,w452_12]
private theorem cov452 : dfaShardWords suffix452 6 = bucket452 := by decide +kernel
theorem close452 (v : List Int) (hv : v ∈ dfaShardWords suffix452 6) : ClosedSkeleton12 v := by
  rw [cov452] at hv
  simp only [bucket452,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k452_0
  · exact hv.symm ▸ k452_1
  · exact hv.symm ▸ k452_2
  · exact hv.symm ▸ k452_3
  · exact hv.symm ▸ k452_4
  · exact hv.symm ▸ k452_5
  · exact hv.symm ▸ k452_6
  · exact hv.symm ▸ k452_7
  · exact hv.symm ▸ k452_8
  · exact hv.symm ▸ k452_9
  · exact hv.symm ▸ k452_10
  · exact hv.symm ▸ k452_11
  · exact hv.symm ▸ k452_12
#print axioms close452
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix453 : List Int := [1,1,6,1,6,1]
private def w453_0 : List Int := [1,-6,-1,-1,-6,1,1,1,6,1,6,1]
private theorem k453_0 : ClosedSkeleton12 w453_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w453_1 : List Int := [1,-6,1,1,-6,1,1,1,6,1,6,1]
private theorem k453_1 : ClosedSkeleton12 w453_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w453_2 : List Int := [-6,-1,6,-1,6,1,1,1,6,1,6,1]
private theorem k453_2 : ClosedSkeleton12 w453_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w453_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w453_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w453_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w453_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w453_2 28 (by decide +kernel))
private def w453_3 : List Int := [1,6,6,6,6,1,1,1,6,1,6,1]
private theorem k453_3 : ClosedSkeleton12 w453_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w453_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w453_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w453_3 16 (by decide +kernel))
  · rw [h]
    right; left
    change testPairs (readPairs w453_3 22 gates3 roots3) links3 = false
    have hp : readPairs w453_3 22 gates3 roots3 = [(code 43,code 30),(code 42,code 47),(code 42,code 46),(code 50,code 12),(code 17,code 51),(code 16,code 49),(code 30,code 13),(code 18,code 8),(code 18,code 32),(code 46,code 3),(code 54,code 22),(code 42,code 9),(code 13,code 43),(code 16,code 53),(code 16,code 50),(code 32,code 27),(code 21,code 5),(code 18,code 29)] := by decide +kernel
    rw [hp] <;> decide +kernel
  · rw [h]
    exact Or.inl (rejects_sound w453_3 28 (by decide +kernel))
private def w453_4 : List Int := [-1,6,-1,-6,-1,-6,1,1,6,1,6,1]
private theorem k453_4 : ClosedSkeleton12 w453_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w453_5 : List Int := [1,6,-1,6,-1,-6,1,1,6,1,6,1]
private theorem k453_5 : ClosedSkeleton12 w453_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w453_6 : List Int := [-1,-6,-1,-6,1,-6,1,1,6,1,6,1]
private theorem k453_6 : ClosedSkeleton12 w453_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w453_7 : List Int := [-6,1,6,6,1,-6,1,1,6,1,6,1]
private theorem k453_7 : ClosedSkeleton12 w453_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w453_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w453_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w453_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w453_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w453_7 28 (by decide +kernel))
private def w453_8 : List Int := [-6,-6,-1,-1,-6,-6,1,1,6,1,6,1]
private theorem k453_8 : ClosedSkeleton12 w453_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w453_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w453_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w453_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w453_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w453_8 28 (by decide +kernel))
private def w453_9 : List Int := [6,-1,-6,-6,-1,6,1,1,6,1,6,1]
private theorem k453_9 : ClosedSkeleton12 w453_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w453_10 : List Int := [6,-1,6,6,-1,6,1,1,6,1,6,1]
private theorem k453_10 : ClosedSkeleton12 w453_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w453_11 : List Int := [6,1,1,1,1,6,1,1,6,1,6,1]
private theorem k453_11 : ClosedSkeleton12 w453_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w453_12 : List Int := [-1,-6,1,-6,1,6,1,1,6,1,6,1]
private theorem k453_12 : ClosedSkeleton12 w453_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket453 : List (List Int) := [w453_0,w453_1,w453_2,w453_3,w453_4,w453_5,w453_6,w453_7,w453_8,w453_9,w453_10,w453_11,w453_12]
private theorem cov453 : dfaShardWords suffix453 6 = bucket453 := by decide +kernel
theorem close453 (v : List Int) (hv : v ∈ dfaShardWords suffix453 6) : ClosedSkeleton12 v := by
  rw [cov453] at hv
  simp only [bucket453,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k453_0
  · exact hv.symm ▸ k453_1
  · exact hv.symm ▸ k453_2
  · exact hv.symm ▸ k453_3
  · exact hv.symm ▸ k453_4
  · exact hv.symm ▸ k453_5
  · exact hv.symm ▸ k453_6
  · exact hv.symm ▸ k453_7
  · exact hv.symm ▸ k453_8
  · exact hv.symm ▸ k453_9
  · exact hv.symm ▸ k453_10
  · exact hv.symm ▸ k453_11
  · exact hv.symm ▸ k453_12
#print axioms close453
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix454 : List Int := [-6,1,6,1,6,1]
private def w454_0 : List Int := [-6,-6,1,-6,-1,-1,-6,1,6,1,6,1]
private theorem k454_0 : ClosedSkeleton12 w454_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w454_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w454_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w454_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w454_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w454_0 28 (by decide +kernel))
private def w454_1 : List Int := [1,1,-6,-1,-6,-1,-6,1,6,1,6,1]
private theorem k454_1 : ClosedSkeleton12 w454_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w454_2 : List Int := [-1,-6,-1,6,6,-1,-6,1,6,1,6,1]
private theorem k454_2 : ClosedSkeleton12 w454_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w454_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w454_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w454_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w454_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w454_2 28 (by decide +kernel))
private def w454_3 : List Int := [6,6,1,-6,1,1,-6,1,6,1,6,1]
private theorem k454_3 : ClosedSkeleton12 w454_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w454_4 : List Int := [1,6,1,-6,-6,1,-6,1,6,1,6,1]
private theorem k454_4 : ClosedSkeleton12 w454_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w454_5 : List Int := [-1,-1,6,1,6,1,-6,1,6,1,6,1]
private theorem k454_5 : ClosedSkeleton12 w454_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w454_6 : List Int := [-6,1,1,-6,-1,-6,-6,1,6,1,6,1]
private theorem k454_6 : ClosedSkeleton12 w454_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w454_7 : List Int := [1,1,-6,-6,-1,-6,-6,1,6,1,6,1]
private theorem k454_7 : ClosedSkeleton12 w454_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w454_8 : List Int := [-1,-6,-6,1,1,-6,-6,1,6,1,6,1]
private theorem k454_8 : ClosedSkeleton12 w454_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w454_9 : List Int := [1,6,1,1,-6,-6,-6,1,6,1,6,1]
private theorem k454_9 : ClosedSkeleton12 w454_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w454_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w454_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w454_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w454_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w454_9 28 (by decide +kernel))
private def w454_10 : List Int := [6,1,6,1,-6,-6,-6,1,6,1,6,1]
private theorem k454_10 : ClosedSkeleton12 w454_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket454 : List (List Int) := [w454_0,w454_1,w454_2,w454_3,w454_4,w454_5,w454_6,w454_7,w454_8,w454_9,w454_10]
private theorem cov454 : dfaShardWords suffix454 6 = bucket454 := by decide +kernel
theorem close454 (v : List Int) (hv : v ∈ dfaShardWords suffix454 6) : ClosedSkeleton12 v := by
  rw [cov454] at hv
  simp only [bucket454,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k454_0
  · exact hv.symm ▸ k454_1
  · exact hv.symm ▸ k454_2
  · exact hv.symm ▸ k454_3
  · exact hv.symm ▸ k454_4
  · exact hv.symm ▸ k454_5
  · exact hv.symm ▸ k454_6
  · exact hv.symm ▸ k454_7
  · exact hv.symm ▸ k454_8
  · exact hv.symm ▸ k454_9
  · exact hv.symm ▸ k454_10
#print axioms close454
end AK3.Cost13.Batch
