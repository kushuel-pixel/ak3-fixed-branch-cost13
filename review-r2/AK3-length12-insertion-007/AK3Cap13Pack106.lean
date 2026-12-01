import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix427 : List Int := [-6,1,6,-1,6,1]
private def w427_0 : List Int := [-6,-6,1,-6,-1,-1,-6,1,6,-1,6,1]
private theorem k427_0 : ClosedSkeleton12 w427_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w427_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w427_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w427_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w427_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w427_0 28 (by decide +kernel))
private def w427_1 : List Int := [1,1,-6,-1,-6,-1,-6,1,6,-1,6,1]
private theorem k427_1 : ClosedSkeleton12 w427_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w427_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w427_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w427_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w427_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w427_1 28 (by decide +kernel))
private def w427_2 : List Int := [-1,-6,-1,6,6,-1,-6,1,6,-1,6,1]
private theorem k427_2 : ClosedSkeleton12 w427_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w427_3 : List Int := [6,6,1,-6,1,1,-6,1,6,-1,6,1]
private theorem k427_3 : ClosedSkeleton12 w427_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w427_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w427_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w427_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w427_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w427_3 28 (by decide +kernel))
private def w427_4 : List Int := [1,6,1,-6,-6,1,-6,1,6,-1,6,1]
private theorem k427_4 : ClosedSkeleton12 w427_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w427_5 : List Int := [-1,-1,6,1,6,1,-6,1,6,-1,6,1]
private theorem k427_5 : ClosedSkeleton12 w427_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w427_6 : List Int := [-6,1,1,-6,-1,-6,-6,1,6,-1,6,1]
private theorem k427_6 : ClosedSkeleton12 w427_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w427_7 : List Int := [1,1,-6,-6,-1,-6,-6,1,6,-1,6,1]
private theorem k427_7 : ClosedSkeleton12 w427_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w427_8 : List Int := [-1,-6,-6,1,1,-6,-6,1,6,-1,6,1]
private theorem k427_8 : ClosedSkeleton12 w427_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w427_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w427_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w427_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w427_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w427_8 28 (by decide +kernel))
private def w427_9 : List Int := [1,6,1,1,-6,-6,-6,1,6,-1,6,1]
private theorem k427_9 : ClosedSkeleton12 w427_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w427_10 : List Int := [6,1,6,1,-6,-6,-6,1,6,-1,6,1]
private theorem k427_10 : ClosedSkeleton12 w427_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket427 : List (List Int) := [w427_0,w427_1,w427_2,w427_3,w427_4,w427_5,w427_6,w427_7,w427_8,w427_9,w427_10]
private theorem cov427 : dfaShardWords suffix427 6 = bucket427 := by decide +kernel
theorem close427 (v : List Int) (hv : v ∈ dfaShardWords suffix427 6) : ClosedSkeleton12 v := by
  rw [cov427] at hv
  simp only [bucket427,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k427_0
  · exact hv.symm ▸ k427_1
  · exact hv.symm ▸ k427_2
  · exact hv.symm ▸ k427_3
  · exact hv.symm ▸ k427_4
  · exact hv.symm ▸ k427_5
  · exact hv.symm ▸ k427_6
  · exact hv.symm ▸ k427_7
  · exact hv.symm ▸ k427_8
  · exact hv.symm ▸ k427_9
  · exact hv.symm ▸ k427_10
#print axioms close427
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix428 : List Int := [6,1,6,-1,6,1]
private def w428_0 : List Int := [-1,6,-1,-1,-1,-1,6,1,6,-1,6,1]
private theorem k428_0 : ClosedSkeleton12 w428_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w428_1 : List Int := [-6,-6,-6,-1,6,-1,6,1,6,-1,6,1]
private theorem k428_1 : ClosedSkeleton12 w428_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w428_2 : List Int := [6,6,6,-1,6,-1,6,1,6,-1,6,1]
private theorem k428_2 : ClosedSkeleton12 w428_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w428_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w428_2 10 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (rejects_sound w428_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w428_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w428_2 28 (by decide +kernel))
private def w428_3 : List Int := [6,6,-1,-6,1,1,6,1,6,-1,6,1]
private theorem k428_3 : ClosedSkeleton12 w428_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w428_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w428_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w428_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w428_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w428_3 28 (by decide +kernel))
private def w428_4 : List Int := [1,1,6,1,-6,1,6,1,6,-1,6,1]
private theorem k428_4 : ClosedSkeleton12 w428_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w428_5 : List Int := [-1,6,1,-6,-6,1,6,1,6,-1,6,1]
private theorem k428_5 : ClosedSkeleton12 w428_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w428_6 : List Int := [1,1,6,1,6,1,6,1,6,-1,6,1]
private theorem k428_6 : ClosedSkeleton12 w428_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w428_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w428_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w428_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w428_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w428_6 28 (by decide +kernel))
private def w428_7 : List Int := [-1,6,1,6,6,1,6,1,6,-1,6,1]
private theorem k428_7 : ClosedSkeleton12 w428_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w428_8 : List Int := [-6,-1,-1,-6,-1,6,6,1,6,-1,6,1]
private theorem k428_8 : ClosedSkeleton12 w428_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w428_9 : List Int := [6,-1,-1,-6,1,6,6,1,6,-1,6,1]
private theorem k428_9 : ClosedSkeleton12 w428_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w428_10 : List Int := [1,6,1,1,6,6,6,1,6,-1,6,1]
private theorem k428_10 : ClosedSkeleton12 w428_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w428_11 : List Int := [6,1,6,1,6,6,6,1,6,-1,6,1]
private theorem k428_11 : ClosedSkeleton12 w428_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w428_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w428_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w428_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w428_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w428_11 28 (by decide +kernel))
def bucket428 : List (List Int) := [w428_0,w428_1,w428_2,w428_3,w428_4,w428_5,w428_6,w428_7,w428_8,w428_9,w428_10,w428_11]
private theorem cov428 : dfaShardWords suffix428 6 = bucket428 := by decide +kernel
theorem close428 (v : List Int) (hv : v ∈ dfaShardWords suffix428 6) : ClosedSkeleton12 v := by
  rw [cov428] at hv
  simp only [bucket428,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k428_0
  · exact hv.symm ▸ k428_1
  · exact hv.symm ▸ k428_2
  · exact hv.symm ▸ k428_3
  · exact hv.symm ▸ k428_4
  · exact hv.symm ▸ k428_5
  · exact hv.symm ▸ k428_6
  · exact hv.symm ▸ k428_7
  · exact hv.symm ▸ k428_8
  · exact hv.symm ▸ k428_9
  · exact hv.symm ▸ k428_10
  · exact hv.symm ▸ k428_11
#print axioms close428
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix429 : List Int := [-1,6,6,-1,6,1]
private def w429_0 : List Int := [1,-6,-1,6,-1,-1,-1,6,6,-1,6,1]
private theorem k429_0 : ClosedSkeleton12 w429_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w429_1 : List Int := [1,-6,1,6,-1,-1,-1,6,6,-1,6,1]
private theorem k429_1 : ClosedSkeleton12 w429_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w429_2 : List Int := [-1,6,6,1,6,-1,-1,6,6,-1,6,1]
private theorem k429_2 : ClosedSkeleton12 w429_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w429_3 : List Int := [-1,6,-1,-1,-1,-6,-1,6,6,-1,6,1]
private theorem k429_3 : ClosedSkeleton12 w429_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w429_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w429_3 10 (by decide +kernel))
  · rw [h]
    right; left
    change testPairs (readPairs w429_3 16 gates3 roots3) links3 = false
    have hp : readPairs w429_3 16 gates3 roots3 = [(code 43,code 28),(code 16,code 3),(code 35,code 40),(code 4,code 2),(code 48,code 33),(code 1,code 36),(code 30,code 37),(code 42,code 27),(code 38,code 7),(code 39,code 52),(code 34,code 14),(code 40,code 31),(code 13,code 6),(code 18,code 12),(code 58,code 1),(code 19,code 10),(code 26,code 55),(code 7,code 25)] := by decide +kernel
    rw [hp] <;> decide +kernel
  · rw [h]
    exact Or.inl (rejects_sound w429_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w429_3 28 (by decide +kernel))
private def w429_4 : List Int := [-1,6,1,1,1,-6,-1,6,6,-1,6,1]
private theorem k429_4 : ClosedSkeleton12 w429_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w429_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w429_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w429_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w429_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w429_4 28 (by decide +kernel))
private def w429_5 : List Int := [-1,-6,-1,-1,-1,6,-1,6,6,-1,6,1]
private theorem k429_5 : ClosedSkeleton12 w429_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w429_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w429_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w429_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w429_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w429_5 28 (by decide +kernel))
private def w429_6 : List Int := [-1,-1,-1,-6,-1,6,-1,6,6,-1,6,1]
private theorem k429_6 : ClosedSkeleton12 w429_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w429_7 : List Int := [1,1,1,-6,-1,6,-1,6,6,-1,6,1]
private theorem k429_7 : ClosedSkeleton12 w429_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w429_8 : List Int := [-1,-6,1,1,1,6,-1,6,6,-1,6,1]
private theorem k429_8 : ClosedSkeleton12 w429_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w429_9 : List Int := [-6,-1,6,6,6,6,-1,6,6,-1,6,1]
private theorem k429_9 : ClosedSkeleton12 w429_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w429_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w429_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w429_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w429_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w429_9 28 (by decide +kernel))
def bucket429 : List (List Int) := [w429_0,w429_1,w429_2,w429_3,w429_4,w429_5,w429_6,w429_7,w429_8,w429_9]
private theorem cov429 : dfaShardWords suffix429 6 = bucket429 := by decide +kernel
theorem close429 (v : List Int) (hv : v ∈ dfaShardWords suffix429 6) : ClosedSkeleton12 v := by
  rw [cov429] at hv
  simp only [bucket429,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k429_0
  · exact hv.symm ▸ k429_1
  · exact hv.symm ▸ k429_2
  · exact hv.symm ▸ k429_3
  · exact hv.symm ▸ k429_4
  · exact hv.symm ▸ k429_5
  · exact hv.symm ▸ k429_6
  · exact hv.symm ▸ k429_7
  · exact hv.symm ▸ k429_8
  · exact hv.symm ▸ k429_9
#print axioms close429
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix430 : List Int := [1,6,6,-1,6,1]
private def w430_0 : List Int := [-6,-6,-6,1,1,1,1,6,6,-1,6,1]
private theorem k430_0 : ClosedSkeleton12 w430_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w430_1 : List Int := [6,6,6,1,1,1,1,6,6,-1,6,1]
private theorem k430_1 : ClosedSkeleton12 w430_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w430_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w430_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w430_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w430_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w430_1 28 (by decide +kernel))
private def w430_2 : List Int := [1,-6,-1,6,1,1,1,6,6,-1,6,1]
private theorem k430_2 : ClosedSkeleton12 w430_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w430_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w430_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w430_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w430_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w430_2 28 (by decide +kernel))
private def w430_3 : List Int := [1,-6,1,6,1,1,1,6,6,-1,6,1]
private theorem k430_3 : ClosedSkeleton12 w430_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w430_4 : List Int := [-6,1,1,-6,-6,1,1,6,6,-1,6,1]
private theorem k430_4 : ClosedSkeleton12 w430_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w430_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w430_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w430_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w430_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w430_4 28 (by decide +kernel))
private def w430_5 : List Int := [1,1,-6,-6,-6,1,1,6,6,-1,6,1]
private theorem k430_5 : ClosedSkeleton12 w430_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w430_6 : List Int := [6,6,1,1,6,1,1,6,6,-1,6,1]
private theorem k430_6 : ClosedSkeleton12 w430_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w430_7 : List Int := [1,1,6,6,6,1,1,6,6,-1,6,1]
private theorem k430_7 : ClosedSkeleton12 w430_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w430_8 : List Int := [6,-1,-6,-1,-1,-6,1,6,6,-1,6,1]
private theorem k430_8 : ClosedSkeleton12 w430_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w430_9 : List Int := [6,-1,6,-1,-1,-6,1,6,6,-1,6,1]
private theorem k430_9 : ClosedSkeleton12 w430_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w430_10 : List Int := [-6,-6,-1,-6,1,-6,1,6,6,-1,6,1]
private theorem k430_10 : ClosedSkeleton12 w430_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w430_11 : List Int := [-6,-6,-1,6,1,-6,1,6,6,-1,6,1]
private theorem k430_11 : ClosedSkeleton12 w430_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w430_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w430_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w430_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w430_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w430_11 28 (by decide +kernel))
private def w430_12 : List Int := [-6,-1,-1,-1,-6,-6,1,6,6,-1,6,1]
private theorem k430_12 : ClosedSkeleton12 w430_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w430_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w430_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w430_12 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w430_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w430_12 28 (by decide +kernel))
private def w430_13 : List Int := [-6,1,1,1,-6,-6,1,6,6,-1,6,1]
private theorem k430_13 : ClosedSkeleton12 w430_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w430_14 : List Int := [1,1,-6,1,-6,-6,1,6,6,-1,6,1]
private theorem k430_14 : ClosedSkeleton12 w430_14 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w430_14 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w430_14 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w430_14 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w430_14 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w430_14 28 (by decide +kernel))
private def w430_15 : List Int := [6,-1,-1,-1,6,6,1,6,6,-1,6,1]
private theorem k430_15 : ClosedSkeleton12 w430_15 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w430_15 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w430_15 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w430_15 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w430_15 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w430_15 28 (by decide +kernel))
private def w430_16 : List Int := [6,1,1,1,6,6,1,6,6,-1,6,1]
private theorem k430_16 : ClosedSkeleton12 w430_16 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket430 : List (List Int) := [w430_0,w430_1,w430_2,w430_3,w430_4,w430_5,w430_6,w430_7,w430_8,w430_9,w430_10,w430_11,w430_12,w430_13,w430_14,w430_15,w430_16]
private theorem cov430 : dfaShardWords suffix430 6 = bucket430 := by decide +kernel
theorem close430 (v : List Int) (hv : v ∈ dfaShardWords suffix430 6) : ClosedSkeleton12 v := by
  rw [cov430] at hv
  simp only [bucket430,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k430_0
  · exact hv.symm ▸ k430_1
  · exact hv.symm ▸ k430_2
  · exact hv.symm ▸ k430_3
  · exact hv.symm ▸ k430_4
  · exact hv.symm ▸ k430_5
  · exact hv.symm ▸ k430_6
  · exact hv.symm ▸ k430_7
  · exact hv.symm ▸ k430_8
  · exact hv.symm ▸ k430_9
  · exact hv.symm ▸ k430_10
  · exact hv.symm ▸ k430_11
  · exact hv.symm ▸ k430_12
  · exact hv.symm ▸ k430_13
  · exact hv.symm ▸ k430_14
  · exact hv.symm ▸ k430_15
  · exact hv.symm ▸ k430_16
#print axioms close430
end AK3.Cost13.Batch
