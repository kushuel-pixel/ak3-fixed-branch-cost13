import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix884 : List Int := [6,-1,6,6,1,6]
private def w884_0 : List Int := [-1,-6,-1,-1,-1,-1,6,-1,6,6,1,6]
private theorem k884_0 : ClosedSkeleton12 w884_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w884_1 : List Int := [-1,-1,-1,-6,-1,-1,6,-1,6,6,1,6]
private theorem k884_1 : ClosedSkeleton12 w884_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w884_2 : List Int := [1,1,1,-6,-1,-1,6,-1,6,6,1,6]
private theorem k884_2 : ClosedSkeleton12 w884_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w884_3 : List Int := [-6,-6,-6,-1,-6,-1,6,-1,6,6,1,6]
private theorem k884_3 : ClosedSkeleton12 w884_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w884_4 : List Int := [6,6,6,-1,-6,-1,6,-1,6,6,1,6]
private theorem k884_4 : ClosedSkeleton12 w884_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w884_5 : List Int := [-6,-1,-6,-6,-6,-1,6,-1,6,6,1,6]
private theorem k884_5 : ClosedSkeleton12 w884_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w884_6 : List Int := [-6,-1,6,6,6,-1,6,-1,6,6,1,6]
private theorem k884_6 : ClosedSkeleton12 w884_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w884_7 : List Int := [6,-1,-1,-1,6,1,6,-1,6,6,1,6]
private theorem k884_7 : ClosedSkeleton12 w884_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w884_8 : List Int := [6,1,1,1,6,1,6,-1,6,6,1,6]
private theorem k884_8 : ClosedSkeleton12 w884_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w884_9 : List Int := [6,-1,-1,-6,-1,6,6,-1,6,6,1,6]
private theorem k884_9 : ClosedSkeleton12 w884_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w884_10 : List Int := [-6,1,6,-1,6,6,6,-1,6,6,1,6]
private theorem k884_10 : ClosedSkeleton12 w884_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w884_11 : List Int := [-6,1,6,1,6,6,6,-1,6,6,1,6]
private theorem k884_11 : ClosedSkeleton12 w884_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w884_12 : List Int := [6,6,1,6,6,6,6,-1,6,6,1,6]
private theorem k884_12 : ClosedSkeleton12 w884_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket884 : List (List Int) := [w884_0,w884_1,w884_2,w884_3,w884_4,w884_5,w884_6,w884_7,w884_8,w884_9,w884_10,w884_11,w884_12]
private theorem cov884 : dfaShardWords suffix884 6 = bucket884 := by decide +kernel
theorem close884 (v : List Int) (hv : v ∈ dfaShardWords suffix884 6) : ClosedSkeleton12 v := by
  rw [cov884] at hv
  simp only [bucket884,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k884_0
  · exact hv.symm ▸ k884_1
  · exact hv.symm ▸ k884_2
  · exact hv.symm ▸ k884_3
  · exact hv.symm ▸ k884_4
  · exact hv.symm ▸ k884_5
  · exact hv.symm ▸ k884_6
  · exact hv.symm ▸ k884_7
  · exact hv.symm ▸ k884_8
  · exact hv.symm ▸ k884_9
  · exact hv.symm ▸ k884_10
  · exact hv.symm ▸ k884_11
  · exact hv.symm ▸ k884_12
#print axioms close884
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix885 : List Int := [1,1,6,6,1,6]
private def w885_0 : List Int := [-6,-1,-1,6,1,1,1,1,6,6,1,6]
private theorem k885_0 : ClosedSkeleton12 w885_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w885_1 : List Int := [6,1,-6,-1,-6,1,1,1,6,6,1,6]
private theorem k885_1 : ClosedSkeleton12 w885_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w885_2 : List Int := [6,6,1,-6,-6,1,1,1,6,6,1,6]
private theorem k885_2 : ClosedSkeleton12 w885_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w885_3 : List Int := [-1,-6,1,1,6,1,1,1,6,6,1,6]
private theorem k885_3 : ClosedSkeleton12 w885_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w885_4 : List Int := [1,6,1,6,-1,-6,1,1,6,6,1,6]
private theorem k885_4 : ClosedSkeleton12 w885_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w885_5 : List Int := [6,1,6,6,-1,-6,1,1,6,6,1,6]
private theorem k885_5 : ClosedSkeleton12 w885_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w885_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w885_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w885_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w885_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w885_5 28 (by decide +kernel))
private def w885_6 : List Int := [-1,6,-1,-6,1,-6,1,1,6,6,1,6]
private theorem k885_6 : ClosedSkeleton12 w885_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w885_7 : List Int := [1,6,-1,6,1,-6,1,1,6,6,1,6]
private theorem k885_7 : ClosedSkeleton12 w885_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w885_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w885_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w885_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w885_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w885_7 28 (by decide +kernel))
private def w885_8 : List Int := [6,6,-1,-1,-6,-6,1,1,6,6,1,6]
private theorem k885_8 : ClosedSkeleton12 w885_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w885_9 : List Int := [-1,6,6,-1,-6,-6,1,1,6,6,1,6]
private theorem k885_9 : ClosedSkeleton12 w885_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w885_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w885_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w885_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w885_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w885_9 28 (by decide +kernel))
private def w885_10 : List Int := [-6,1,1,1,1,6,1,1,6,6,1,6]
private theorem k885_10 : ClosedSkeleton12 w885_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w885_11 : List Int := [1,1,-6,1,1,6,1,1,6,6,1,6]
private theorem k885_11 : ClosedSkeleton12 w885_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket885 : List (List Int) := [w885_0,w885_1,w885_2,w885_3,w885_4,w885_5,w885_6,w885_7,w885_8,w885_9,w885_10,w885_11]
private theorem cov885 : dfaShardWords suffix885 6 = bucket885 := by decide +kernel
theorem close885 (v : List Int) (hv : v ∈ dfaShardWords suffix885 6) : ClosedSkeleton12 v := by
  rw [cov885] at hv
  simp only [bucket885,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k885_0
  · exact hv.symm ▸ k885_1
  · exact hv.symm ▸ k885_2
  · exact hv.symm ▸ k885_3
  · exact hv.symm ▸ k885_4
  · exact hv.symm ▸ k885_5
  · exact hv.symm ▸ k885_6
  · exact hv.symm ▸ k885_7
  · exact hv.symm ▸ k885_8
  · exact hv.symm ▸ k885_9
  · exact hv.symm ▸ k885_10
  · exact hv.symm ▸ k885_11
#print axioms close885
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix886 : List Int := [-6,1,6,6,1,6]
private def w886_0 : List Int := [-6,1,-6,-1,-1,-1,-6,1,6,6,1,6]
private theorem k886_0 : ClosedSkeleton12 w886_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w886_1 : List Int := [1,6,1,-6,-6,-1,-6,1,6,6,1,6]
private theorem k886_1 : ClosedSkeleton12 w886_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w886_2 : List Int := [-1,-1,6,1,6,-1,-6,1,6,6,1,6]
private theorem k886_2 : ClosedSkeleton12 w886_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w886_3 : List Int := [-6,1,-6,1,1,1,-6,1,6,6,1,6]
private theorem k886_3 : ClosedSkeleton12 w886_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w886_4 : List Int := [-6,-6,1,-6,1,1,-6,1,6,6,1,6]
private theorem k886_4 : ClosedSkeleton12 w886_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w886_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w886_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w886_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w886_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w886_4 28 (by decide +kernel))
private def w886_5 : List Int := [1,1,6,-1,-6,1,-6,1,6,6,1,6]
private theorem k886_5 : ClosedSkeleton12 w886_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w886_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w886_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w886_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w886_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w886_5 28 (by decide +kernel))
private def w886_6 : List Int := [1,6,-1,-6,-6,1,-6,1,6,6,1,6]
private theorem k886_6 : ClosedSkeleton12 w886_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w886_7 : List Int := [-1,-1,6,-1,6,1,-6,1,6,6,1,6]
private theorem k886_7 : ClosedSkeleton12 w886_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w886_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w886_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w886_7 16 (by decide +kernel))
  · rw [h]
    right; left
    change testPairs (readPairs w886_7 22 gates3 roots3) links3 = false
    have hp : readPairs w886_7 22 gates3 roots3 = [(code 49,code 28),(code 5,code 24),(code 53,code 40),(code 51,code 6),(code 17,code 26),(code 2,code 17),(code 9,code 37),(code 51,code 24),(code 47,code 7),(code 22,code 28),(code 54,code 48),(code 52,code 54),(code 29,code 6),(code 22,code 24),(code 8,code 1),(code 5,code 37),(code 21,code 34),(code 10,code 21)] := by decide +kernel
    rw [hp] <;> decide +kernel
  · rw [h]
    exact Or.inl (rejects_sound w886_7 28 (by decide +kernel))
private def w886_8 : List Int := [-1,6,-1,6,6,1,-6,1,6,6,1,6]
private theorem k886_8 : ClosedSkeleton12 w886_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w886_9 : List Int := [1,1,6,6,-1,-6,-6,1,6,6,1,6]
private theorem k886_9 : ClosedSkeleton12 w886_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w886_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w886_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w886_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w886_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w886_9 28 (by decide +kernel))
private def w886_10 : List Int := [-1,6,6,1,1,-6,-6,1,6,6,1,6]
private theorem k886_10 : ClosedSkeleton12 w886_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w886_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w886_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w886_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w886_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w886_10 28 (by decide +kernel))
private def w886_11 : List Int := [-6,-6,-6,-6,1,-6,-6,1,6,6,1,6]
private theorem k886_11 : ClosedSkeleton12 w886_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w886_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w886_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w886_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w886_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w886_11 28 (by decide +kernel))
private def w886_12 : List Int := [-6,1,6,-1,-6,-6,-6,1,6,6,1,6]
private theorem k886_12 : ClosedSkeleton12 w886_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w886_13 : List Int := [-6,1,6,1,-6,-6,-6,1,6,6,1,6]
private theorem k886_13 : ClosedSkeleton12 w886_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket886 : List (List Int) := [w886_0,w886_1,w886_2,w886_3,w886_4,w886_5,w886_6,w886_7,w886_8,w886_9,w886_10,w886_11,w886_12,w886_13]
private theorem cov886 : dfaShardWords suffix886 6 = bucket886 := by decide +kernel
theorem close886 (v : List Int) (hv : v ∈ dfaShardWords suffix886 6) : ClosedSkeleton12 v := by
  rw [cov886] at hv
  simp only [bucket886,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k886_0
  · exact hv.symm ▸ k886_1
  · exact hv.symm ▸ k886_2
  · exact hv.symm ▸ k886_3
  · exact hv.symm ▸ k886_4
  · exact hv.symm ▸ k886_5
  · exact hv.symm ▸ k886_6
  · exact hv.symm ▸ k886_7
  · exact hv.symm ▸ k886_8
  · exact hv.symm ▸ k886_9
  · exact hv.symm ▸ k886_10
  · exact hv.symm ▸ k886_11
  · exact hv.symm ▸ k886_12
  · exact hv.symm ▸ k886_13
#print axioms close886
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix887 : List Int := [6,1,6,6,1,6]
private def w887_0 : List Int := [-1,-6,-1,-1,-1,-1,6,1,6,6,1,6]
private theorem k887_0 : ClosedSkeleton12 w887_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w887_1 : List Int := [-1,-1,-1,-6,-1,-1,6,1,6,6,1,6]
private theorem k887_1 : ClosedSkeleton12 w887_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w887_2 : List Int := [1,1,1,-6,-1,-1,6,1,6,6,1,6]
private theorem k887_2 : ClosedSkeleton12 w887_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w887_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w887_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w887_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w887_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w887_2 28 (by decide +kernel))
private def w887_3 : List Int := [-6,-6,-6,-1,-6,-1,6,1,6,6,1,6]
private theorem k887_3 : ClosedSkeleton12 w887_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w887_4 : List Int := [6,6,6,-1,-6,-1,6,1,6,6,1,6]
private theorem k887_4 : ClosedSkeleton12 w887_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w887_5 : List Int := [-6,-1,-6,-6,-6,-1,6,1,6,6,1,6]
private theorem k887_5 : ClosedSkeleton12 w887_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w887_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w887_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w887_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w887_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w887_5 28 (by decide +kernel))
private def w887_6 : List Int := [-6,-1,6,6,6,-1,6,1,6,6,1,6]
private theorem k887_6 : ClosedSkeleton12 w887_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w887_7 : List Int := [6,-1,-1,-1,6,1,6,1,6,6,1,6]
private theorem k887_7 : ClosedSkeleton12 w887_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w887_8 : List Int := [6,1,1,1,6,1,6,1,6,6,1,6]
private theorem k887_8 : ClosedSkeleton12 w887_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w887_9 : List Int := [6,-1,-1,-6,-1,6,6,1,6,6,1,6]
private theorem k887_9 : ClosedSkeleton12 w887_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w887_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w887_9 10 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w887_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w887_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w887_9 28 (by decide +kernel))
private def w887_10 : List Int := [-6,1,6,-1,6,6,6,1,6,6,1,6]
private theorem k887_10 : ClosedSkeleton12 w887_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w887_11 : List Int := [-6,1,6,1,6,6,6,1,6,6,1,6]
private theorem k887_11 : ClosedSkeleton12 w887_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w887_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w887_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w887_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w887_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w887_11 28 (by decide +kernel))
private def w887_12 : List Int := [6,6,1,6,6,6,6,1,6,6,1,6]
private theorem k887_12 : ClosedSkeleton12 w887_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket887 : List (List Int) := [w887_0,w887_1,w887_2,w887_3,w887_4,w887_5,w887_6,w887_7,w887_8,w887_9,w887_10,w887_11,w887_12]
private theorem cov887 : dfaShardWords suffix887 6 = bucket887 := by decide +kernel
theorem close887 (v : List Int) (hv : v ∈ dfaShardWords suffix887 6) : ClosedSkeleton12 v := by
  rw [cov887] at hv
  simp only [bucket887,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k887_0
  · exact hv.symm ▸ k887_1
  · exact hv.symm ▸ k887_2
  · exact hv.symm ▸ k887_3
  · exact hv.symm ▸ k887_4
  · exact hv.symm ▸ k887_5
  · exact hv.symm ▸ k887_6
  · exact hv.symm ▸ k887_7
  · exact hv.symm ▸ k887_8
  · exact hv.symm ▸ k887_9
  · exact hv.symm ▸ k887_10
  · exact hv.symm ▸ k887_11
  · exact hv.symm ▸ k887_12
#print axioms close887
end AK3.Cost13.Batch
