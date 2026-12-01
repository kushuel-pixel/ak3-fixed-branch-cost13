import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix203 : List Int := [6,1,-6,1,6,-1]
private def w203_0 : List Int := [1,-6,-1,-1,-1,-1,6,1,-6,1,6,-1]
private theorem k203_0 : ClosedSkeleton12 w203_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w203_1 : List Int := [-6,-6,-6,1,-6,-1,6,1,-6,1,6,-1]
private theorem k203_1 : ClosedSkeleton12 w203_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w203_2 : List Int := [6,6,6,1,-6,-1,6,1,-6,1,6,-1]
private theorem k203_2 : ClosedSkeleton12 w203_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w203_3 : List Int := [1,-6,1,1,1,1,6,1,-6,1,6,-1]
private theorem k203_3 : ClosedSkeleton12 w203_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w203_4 : List Int := [-6,-6,-6,1,-6,1,6,1,-6,1,6,-1]
private theorem k203_4 : ClosedSkeleton12 w203_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w203_5 : List Int := [6,6,6,1,-6,1,6,1,-6,1,6,-1]
private theorem k203_5 : ClosedSkeleton12 w203_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w203_6 : List Int := [6,-1,-1,6,-1,6,6,1,-6,1,6,-1]
private theorem k203_6 : ClosedSkeleton12 w203_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w203_7 : List Int := [-6,-1,6,-1,6,6,6,1,-6,1,6,-1]
private theorem k203_7 : ClosedSkeleton12 w203_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w203_8 : List Int := [1,6,6,6,6,6,6,1,-6,1,6,-1]
private theorem k203_8 : ClosedSkeleton12 w203_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket203 : List (List Int) := [w203_0,w203_1,w203_2,w203_3,w203_4,w203_5,w203_6,w203_7,w203_8]
private theorem cov203 : dfaShardWords suffix203 6 = bucket203 := by decide +kernel
theorem close203 (v : List Int) (hv : v ∈ dfaShardWords suffix203 6) : ClosedSkeleton12 v := by
  rw [cov203] at hv
  simp only [bucket203,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k203_0
  · exact hv.symm ▸ k203_1
  · exact hv.symm ▸ k203_2
  · exact hv.symm ▸ k203_3
  · exact hv.symm ▸ k203_4
  · exact hv.symm ▸ k203_5
  · exact hv.symm ▸ k203_6
  · exact hv.symm ▸ k203_7
  · exact hv.symm ▸ k203_8
#print axioms close203
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix204 : List Int := [-1,-6,-6,1,6,-1]
private def w204_0 : List Int := [-6,-1,6,6,-1,-1,-1,-6,-6,1,6,-1]
private theorem k204_0 : ClosedSkeleton12 w204_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w204_1 : List Int := [1,-6,-6,-1,-6,-1,-1,-6,-6,1,6,-1]
private theorem k204_1 : ClosedSkeleton12 w204_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w204_2 : List Int := [-6,-1,-6,-1,-1,-6,-1,-6,-6,1,6,-1]
private theorem k204_2 : ClosedSkeleton12 w204_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w204_3 : List Int := [6,6,-1,-6,1,-6,-1,-6,-6,1,6,-1]
private theorem k204_3 : ClosedSkeleton12 w204_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w204_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w204_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w204_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w204_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w204_3 28 gates3 roots3) links3 (by decide +kernel)))
private def w204_4 : List Int := [1,1,6,1,-6,-6,-1,-6,-6,1,6,-1]
private theorem k204_4 : ClosedSkeleton12 w204_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w204_5 : List Int := [-1,6,1,-6,-6,-6,-1,-6,-6,1,6,-1]
private theorem k204_5 : ClosedSkeleton12 w204_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w204_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w204_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w204_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w204_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w204_5 28 (by decide +kernel))
private def w204_6 : List Int := [-6,-1,-6,-1,-1,6,-1,-6,-6,1,6,-1]
private theorem k204_6 : ClosedSkeleton12 w204_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w204_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w204_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w204_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w204_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w204_6 28 (by decide +kernel))
private def w204_7 : List Int := [6,6,-1,-6,1,6,-1,-6,-6,1,6,-1]
private theorem k204_7 : ClosedSkeleton12 w204_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w204_8 : List Int := [1,1,6,1,6,6,-1,-6,-6,1,6,-1]
private theorem k204_8 : ClosedSkeleton12 w204_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w204_9 : List Int := [-1,6,1,6,6,6,-1,-6,-6,1,6,-1]
private theorem k204_9 : ClosedSkeleton12 w204_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket204 : List (List Int) := [w204_0,w204_1,w204_2,w204_3,w204_4,w204_5,w204_6,w204_7,w204_8,w204_9]
private theorem cov204 : dfaShardWords suffix204 6 = bucket204 := by decide +kernel
theorem close204 (v : List Int) (hv : v ∈ dfaShardWords suffix204 6) : ClosedSkeleton12 v := by
  rw [cov204] at hv
  simp only [bucket204,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k204_0
  · exact hv.symm ▸ k204_1
  · exact hv.symm ▸ k204_2
  · exact hv.symm ▸ k204_3
  · exact hv.symm ▸ k204_4
  · exact hv.symm ▸ k204_5
  · exact hv.symm ▸ k204_6
  · exact hv.symm ▸ k204_7
  · exact hv.symm ▸ k204_8
  · exact hv.symm ▸ k204_9
#print axioms close204
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix205 : List Int := [1,-6,-6,1,6,-1]
private def w205_0 : List Int := [-6,-1,6,6,1,1,1,-6,-6,1,6,-1]
private theorem k205_0 : ClosedSkeleton12 w205_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w205_1 : List Int := [-1,-6,-6,1,-6,1,1,-6,-6,1,6,-1]
private theorem k205_1 : ClosedSkeleton12 w205_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w205_2 : List Int := [-1,-6,-6,1,6,1,1,-6,-6,1,6,-1]
private theorem k205_2 : ClosedSkeleton12 w205_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w205_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w205_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w205_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w205_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w205_2 28 (by decide +kernel))
private def w205_3 : List Int := [6,1,6,-1,-1,-6,1,-6,-6,1,6,-1]
private theorem k205_3 : ClosedSkeleton12 w205_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w205_4 : List Int := [-6,-6,1,6,1,-6,1,-6,-6,1,6,-1]
private theorem k205_4 : ClosedSkeleton12 w205_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w205_5 : List Int := [-1,6,-1,-6,-6,-6,1,-6,-6,1,6,-1]
private theorem k205_5 : ClosedSkeleton12 w205_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w205_6 : List Int := [6,1,-6,-1,-1,6,1,-6,-6,1,6,-1]
private theorem k205_6 : ClosedSkeleton12 w205_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w205_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w205_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w205_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w205_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w205_6 28 (by decide +kernel))
private def w205_7 : List Int := [6,6,1,-6,-1,6,1,-6,-6,1,6,-1]
private theorem k205_7 : ClosedSkeleton12 w205_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w205_8 : List Int := [-6,1,-6,1,1,6,1,-6,-6,1,6,-1]
private theorem k205_8 : ClosedSkeleton12 w205_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w205_9 : List Int := [-6,-6,1,-6,1,6,1,-6,-6,1,6,-1]
private theorem k205_9 : ClosedSkeleton12 w205_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w205_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w205_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w205_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w205_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w205_9 28 (by decide +kernel))
private def w205_10 : List Int := [-1,-1,6,-1,6,6,1,-6,-6,1,6,-1]
private theorem k205_10 : ClosedSkeleton12 w205_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w205_10 4 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (rejects_sound w205_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w205_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w205_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w205_10 28 (by decide +kernel))
private def w205_11 : List Int := [-1,6,-1,6,6,6,1,-6,-6,1,6,-1]
private theorem k205_11 : ClosedSkeleton12 w205_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket205 : List (List Int) := [w205_0,w205_1,w205_2,w205_3,w205_4,w205_5,w205_6,w205_7,w205_8,w205_9,w205_10,w205_11]
private theorem cov205 : dfaShardWords suffix205 6 = bucket205 := by decide +kernel
theorem close205 (v : List Int) (hv : v ∈ dfaShardWords suffix205 6) : ClosedSkeleton12 v := by
  rw [cov205] at hv
  simp only [bucket205,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k205_0
  · exact hv.symm ▸ k205_1
  · exact hv.symm ▸ k205_2
  · exact hv.symm ▸ k205_3
  · exact hv.symm ▸ k205_4
  · exact hv.symm ▸ k205_5
  · exact hv.symm ▸ k205_6
  · exact hv.symm ▸ k205_7
  · exact hv.symm ▸ k205_8
  · exact hv.symm ▸ k205_9
  · exact hv.symm ▸ k205_10
  · exact hv.symm ▸ k205_11
#print axioms close205
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix206 : List Int := [-6,-6,-6,1,6,-1]
private def w206_0 : List Int := [6,6,-1,-1,-1,-1,-6,-6,-6,1,6,-1]
private theorem k206_0 : ClosedSkeleton12 w206_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w206_1 : List Int := [-1,6,6,-1,-1,-1,-6,-6,-6,1,6,-1]
private theorem k206_1 : ClosedSkeleton12 w206_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w206_2 : List Int := [-6,-1,6,1,-6,-1,-6,-6,-6,1,6,-1]
private theorem k206_2 : ClosedSkeleton12 w206_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w206_3 : List Int := [6,-1,-6,1,6,-1,-6,-6,-6,1,6,-1]
private theorem k206_3 : ClosedSkeleton12 w206_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w206_4 : List Int := [6,-1,6,1,6,-1,-6,-6,-6,1,6,-1]
private theorem k206_4 : ClosedSkeleton12 w206_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w206_5 : List Int := [-1,-1,-1,6,6,-1,-6,-6,-6,1,6,-1]
private theorem k206_5 : ClosedSkeleton12 w206_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    right; left
    change testPairs (readPairs w206_5 4 gates3 roots3) links3 = false
    have hp : readPairs w206_5 4 gates3 roots3 = [(code 0,code 47),(code 14,code 29),(code 20,code 30),(code 12,code 30),(code 30,code 16),(code 6,code 11),(code 0,code 8),(code 55,code 49),(code 56,code 13),(code 3,code 13),(code 13,code 42),(code 28,code 41),(code 0,code 53),(code 33,code 9),(code 45,code 43),(code 27,code 43),(code 43,code 18),(code 37,code 59)] := by decide +kernel
    rw [hp] <;> decide +kernel
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w206_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w206_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w206_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w206_5 28 (by decide +kernel))
private def w206_6 : List Int := [1,1,1,6,6,-1,-6,-6,-6,1,6,-1]
private theorem k206_6 : ClosedSkeleton12 w206_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w206_7 : List Int := [-1,6,6,1,1,1,-6,-6,-6,1,6,-1]
private theorem k206_7 : ClosedSkeleton12 w206_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w206_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w206_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w206_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w206_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w206_7 28 (by decide +kernel))
private def w206_8 : List Int := [-6,-6,-6,-6,1,1,-6,-6,-6,1,6,-1]
private theorem k206_8 : ClosedSkeleton12 w206_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w206_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w206_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w206_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w206_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w206_8 28 (by decide +kernel))
private def w206_9 : List Int := [-6,1,6,-1,-6,1,-6,-6,-6,1,6,-1]
private theorem k206_9 : ClosedSkeleton12 w206_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w206_10 : List Int := [-6,1,6,1,-6,1,-6,-6,-6,1,6,-1]
private theorem k206_10 : ClosedSkeleton12 w206_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w206_11 : List Int := [6,1,-6,-1,6,1,-6,-6,-6,1,6,-1]
private theorem k206_11 : ClosedSkeleton12 w206_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w206_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w206_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w206_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w206_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w206_11 28 (by decide +kernel))
private def w206_12 : List Int := [-1,-6,1,6,-1,-6,-6,-6,-6,1,6,-1]
private theorem k206_12 : ClosedSkeleton12 w206_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w206_13 : List Int := [-6,-6,-6,1,1,-6,-6,-6,-6,1,6,-1]
private theorem k206_13 : ClosedSkeleton12 w206_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w206_14 : List Int := [6,6,6,1,1,-6,-6,-6,-6,1,6,-1]
private theorem k206_14 : ClosedSkeleton12 w206_14 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w206_14 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w206_14 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w206_14 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w206_14 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w206_14 28 (by decide +kernel))
private def w206_15 : List Int := [1,-6,-1,6,1,-6,-6,-6,-6,1,6,-1]
private theorem k206_15 : ClosedSkeleton12 w206_15 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w206_16 : List Int := [1,-6,1,6,1,-6,-6,-6,-6,1,6,-1]
private theorem k206_16 : ClosedSkeleton12 w206_16 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w206_17 : List Int := [-6,1,1,-6,-6,-6,-6,-6,-6,1,6,-1]
private theorem k206_17 : ClosedSkeleton12 w206_17 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w206_18 : List Int := [1,1,-6,-6,-6,-6,-6,-6,-6,1,6,-1]
private theorem k206_18 : ClosedSkeleton12 w206_18 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w206_18 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w206_18 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w206_18 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w206_18 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w206_18 28 (by decide +kernel))
def bucket206 : List (List Int) := [w206_0,w206_1,w206_2,w206_3,w206_4,w206_5,w206_6,w206_7,w206_8,w206_9,w206_10,w206_11,w206_12,w206_13,w206_14,w206_15,w206_16,w206_17,w206_18]
private theorem cov206 : dfaShardWords suffix206 6 = bucket206 := by decide +kernel
theorem close206 (v : List Int) (hv : v ∈ dfaShardWords suffix206 6) : ClosedSkeleton12 v := by
  rw [cov206] at hv
  simp only [bucket206,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k206_0
  · exact hv.symm ▸ k206_1
  · exact hv.symm ▸ k206_2
  · exact hv.symm ▸ k206_3
  · exact hv.symm ▸ k206_4
  · exact hv.symm ▸ k206_5
  · exact hv.symm ▸ k206_6
  · exact hv.symm ▸ k206_7
  · exact hv.symm ▸ k206_8
  · exact hv.symm ▸ k206_9
  · exact hv.symm ▸ k206_10
  · exact hv.symm ▸ k206_11
  · exact hv.symm ▸ k206_12
  · exact hv.symm ▸ k206_13
  · exact hv.symm ▸ k206_14
  · exact hv.symm ▸ k206_15
  · exact hv.symm ▸ k206_16
  · exact hv.symm ▸ k206_17
  · exact hv.symm ▸ k206_18
#print axioms close206
end AK3.Cost13.Batch
