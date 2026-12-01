import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix199 : List Int := [-6,-1,-6,1,6,-1]
private def w199_0 : List Int := [-6,-6,-1,-6,-1,-1,-6,-1,-6,1,6,-1]
private theorem k199_0 : ClosedSkeleton12 w199_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w199_1 : List Int := [-6,-6,-1,6,-1,-1,-6,-1,-6,1,6,-1]
private theorem k199_1 : ClosedSkeleton12 w199_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w199_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w199_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w199_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w199_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w199_1 28 (by decide +kernel))
private def w199_2 : List Int := [-1,-1,6,1,-6,-1,-6,-1,-6,1,6,-1]
private theorem k199_2 : ClosedSkeleton12 w199_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w199_3 : List Int := [6,1,-6,-6,-6,-1,-6,-1,-6,1,6,-1]
private theorem k199_3 : ClosedSkeleton12 w199_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w199_4 : List Int := [1,6,1,6,6,-1,-6,-1,-6,1,6,-1]
private theorem k199_4 : ClosedSkeleton12 w199_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w199_5 : List Int := [6,1,6,6,6,-1,-6,-1,-6,1,6,-1]
private theorem k199_5 : ClosedSkeleton12 w199_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w199_6 : List Int := [6,-1,-6,-6,-6,1,-6,-1,-6,1,6,-1]
private theorem k199_6 : ClosedSkeleton12 w199_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w199_7 : List Int := [6,-1,6,6,6,1,-6,-1,-6,1,6,-1]
private theorem k199_7 : ClosedSkeleton12 w199_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w199_8 : List Int := [6,6,-1,-1,-1,-6,-6,-1,-6,1,6,-1]
private theorem k199_8 : ClosedSkeleton12 w199_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w199_9 : List Int := [-1,6,6,-1,-1,-6,-6,-1,-6,1,6,-1]
private theorem k199_9 : ClosedSkeleton12 w199_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w199_10 : List Int := [6,6,1,1,1,-6,-6,-1,-6,1,6,-1]
private theorem k199_10 : ClosedSkeleton12 w199_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w199_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w199_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w199_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w199_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w199_10 28 (by decide +kernel))
private def w199_11 : List Int := [1,1,6,6,1,-6,-6,-1,-6,1,6,-1]
private theorem k199_11 : ClosedSkeleton12 w199_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w199_12 : List Int := [-6,-1,6,1,-6,-6,-6,-1,-6,1,6,-1]
private theorem k199_12 : ClosedSkeleton12 w199_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket199 : List (List Int) := [w199_0,w199_1,w199_2,w199_3,w199_4,w199_5,w199_6,w199_7,w199_8,w199_9,w199_10,w199_11,w199_12]
private theorem cov199 : dfaShardWords suffix199 6 = bucket199 := by decide +kernel
theorem close199 (v : List Int) (hv : v ∈ dfaShardWords suffix199 6) : ClosedSkeleton12 v := by
  rw [cov199] at hv
  simp only [bucket199,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k199_0
  · exact hv.symm ▸ k199_1
  · exact hv.symm ▸ k199_2
  · exact hv.symm ▸ k199_3
  · exact hv.symm ▸ k199_4
  · exact hv.symm ▸ k199_5
  · exact hv.symm ▸ k199_6
  · exact hv.symm ▸ k199_7
  · exact hv.symm ▸ k199_8
  · exact hv.symm ▸ k199_9
  · exact hv.symm ▸ k199_10
  · exact hv.symm ▸ k199_11
  · exact hv.symm ▸ k199_12
#print axioms close199
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix200 : List Int := [6,-1,-6,1,6,-1]
private def w200_0 : List Int := [-6,1,-6,-6,-6,-1,6,-1,-6,1,6,-1]
private theorem k200_0 : ClosedSkeleton12 w200_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w200_1 : List Int := [-6,1,6,6,6,-1,6,-1,-6,1,6,-1]
private theorem k200_1 : ClosedSkeleton12 w200_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    right; left
    change testPairs (readPairs w200_1 4 gates3 roots3) links3 = false
    have hp : readPairs w200_1 4 gates3 roots3 = [(code 51,code 47),(code 24,code 25),(code 59,code 26),(code 39,code 15),(code 30,code 50),(code 9,code 53),(code 22,code 8),(code 24,code 36),(code 11,code 48),(code 19,code 15),(code 13,code 46),(code 29,code 47),(code 5,code 53),(code 24,code 31),(code 41,code 34),(code 4,code 15),(code 43,code 32),(code 49,code 8)] := by decide +kernel
    rw [hp] <;> decide +kernel
  · rw [h]
    exact Or.inl (rejects_sound w200_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w200_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w200_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w200_1 28 (by decide +kernel))
private def w200_2 : List Int := [-1,-6,1,1,1,1,6,-1,-6,1,6,-1]
private theorem k200_2 : ClosedSkeleton12 w200_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w200_3 : List Int := [-6,-6,-6,-1,-6,1,6,-1,-6,1,6,-1]
private theorem k200_3 : ClosedSkeleton12 w200_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w200_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w200_3 10 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w200_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w200_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w200_3 28 (by decide +kernel))
private def w200_4 : List Int := [6,6,6,-1,-6,1,6,-1,-6,1,6,-1]
private theorem k200_4 : ClosedSkeleton12 w200_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w200_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w200_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w200_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w200_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w200_4 28 (by decide +kernel))
private def w200_5 : List Int := [-6,-1,-6,-6,-6,1,6,-1,-6,1,6,-1]
private theorem k200_5 : ClosedSkeleton12 w200_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w200_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w200_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w200_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w200_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w200_5 28 (by decide +kernel))
private def w200_6 : List Int := [-6,-1,6,6,6,1,6,-1,-6,1,6,-1]
private theorem k200_6 : ClosedSkeleton12 w200_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w200_7 : List Int := [-6,-6,-1,-1,-1,6,6,-1,-6,1,6,-1]
private theorem k200_7 : ClosedSkeleton12 w200_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w200_8 : List Int := [-6,-6,1,1,1,6,6,-1,-6,1,6,-1]
private theorem k200_8 : ClosedSkeleton12 w200_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w200_9 : List Int := [6,1,1,-6,1,6,6,-1,-6,1,6,-1]
private theorem k200_9 : ClosedSkeleton12 w200_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w200_10 : List Int := [6,1,1,6,1,6,6,-1,-6,1,6,-1]
private theorem k200_10 : ClosedSkeleton12 w200_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w200_11 : List Int := [-6,-1,6,1,6,6,6,-1,-6,1,6,-1]
private theorem k200_11 : ClosedSkeleton12 w200_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket200 : List (List Int) := [w200_0,w200_1,w200_2,w200_3,w200_4,w200_5,w200_6,w200_7,w200_8,w200_9,w200_10,w200_11]
private theorem cov200 : dfaShardWords suffix200 6 = bucket200 := by decide +kernel
theorem close200 (v : List Int) (hv : v ∈ dfaShardWords suffix200 6) : ClosedSkeleton12 v := by
  rw [cov200] at hv
  simp only [bucket200,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k200_0
  · exact hv.symm ▸ k200_1
  · exact hv.symm ▸ k200_2
  · exact hv.symm ▸ k200_3
  · exact hv.symm ▸ k200_4
  · exact hv.symm ▸ k200_5
  · exact hv.symm ▸ k200_6
  · exact hv.symm ▸ k200_7
  · exact hv.symm ▸ k200_8
  · exact hv.symm ▸ k200_9
  · exact hv.symm ▸ k200_10
  · exact hv.symm ▸ k200_11
#print axioms close200
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix201 : List Int := [1,1,-6,1,6,-1]
private def w201_0 : List Int := [1,1,1,1,1,1,1,1,-6,1,6,-1]
private theorem k201_0 : ClosedSkeleton12 w201_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w201_1 : List Int := [6,6,-1,-6,-6,1,1,1,-6,1,6,-1]
private theorem k201_1 : ClosedSkeleton12 w201_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w201_2 : List Int := [1,6,1,-6,-1,-6,1,1,-6,1,6,-1]
private theorem k201_2 : ClosedSkeleton12 w201_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w201_3 : List Int := [6,-1,-6,-6,1,-6,1,1,-6,1,6,-1]
private theorem k201_3 : ClosedSkeleton12 w201_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w201_4 : List Int := [6,-1,6,6,1,-6,1,1,-6,1,6,-1]
private theorem k201_4 : ClosedSkeleton12 w201_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w201_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w201_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w201_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w201_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w201_4 28 (by decide +kernel))
private def w201_5 : List Int := [-1,6,6,1,-6,-6,1,1,-6,1,6,-1]
private theorem k201_5 : ClosedSkeleton12 w201_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w201_6 : List Int := [-6,-6,-6,-6,-6,-6,1,1,-6,1,6,-1]
private theorem k201_6 : ClosedSkeleton12 w201_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w201_7 : List Int := [1,1,-6,-1,-1,6,1,1,-6,1,6,-1]
private theorem k201_7 : ClosedSkeleton12 w201_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w201_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w201_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w201_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w201_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w201_7 28 (by decide +kernel))
private def w201_8 : List Int := [6,6,6,6,6,6,1,1,-6,1,6,-1]
private theorem k201_8 : ClosedSkeleton12 w201_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket201 : List (List Int) := [w201_0,w201_1,w201_2,w201_3,w201_4,w201_5,w201_6,w201_7,w201_8]
private theorem cov201 : dfaShardWords suffix201 6 = bucket201 := by decide +kernel
theorem close201 (v : List Int) (hv : v ∈ dfaShardWords suffix201 6) : ClosedSkeleton12 v := by
  rw [cov201] at hv
  simp only [bucket201,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k201_0
  · exact hv.symm ▸ k201_1
  · exact hv.symm ▸ k201_2
  · exact hv.symm ▸ k201_3
  · exact hv.symm ▸ k201_4
  · exact hv.symm ▸ k201_5
  · exact hv.symm ▸ k201_6
  · exact hv.symm ▸ k201_7
  · exact hv.symm ▸ k201_8
#print axioms close201
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix202 : List Int := [-6,1,-6,1,6,-1]
private def w202_0 : List Int := [-6,-6,1,6,1,1,-6,1,-6,1,6,-1]
private theorem k202_0 : ClosedSkeleton12 w202_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w202_1 : List Int := [-1,6,-1,-6,-6,1,-6,1,-6,1,6,-1]
private theorem k202_1 : ClosedSkeleton12 w202_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w202_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w202_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w202_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w202_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w202_1 28 (by decide +kernel))
private def w202_2 : List Int := [1,1,6,-1,6,1,-6,1,-6,1,6,-1]
private theorem k202_2 : ClosedSkeleton12 w202_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w202_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w202_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w202_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w202_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w202_2 28 (by decide +kernel))
private def w202_3 : List Int := [1,6,6,-1,-1,-6,-6,1,-6,1,6,-1]
private theorem k202_3 : ClosedSkeleton12 w202_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w202_4 : List Int := [-1,-1,6,6,-1,-6,-6,1,-6,1,6,-1]
private theorem k202_4 : ClosedSkeleton12 w202_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w202_5 : List Int := [1,6,6,1,1,-6,-6,1,-6,1,6,-1]
private theorem k202_5 : ClosedSkeleton12 w202_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w202_6 : List Int := [-1,-1,6,6,1,-6,-6,1,-6,1,6,-1]
private theorem k202_6 : ClosedSkeleton12 w202_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w202_7 : List Int := [-6,-1,6,-1,-6,-6,-6,1,-6,1,6,-1]
private theorem k202_7 : ClosedSkeleton12 w202_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w202_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w202_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w202_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w202_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w202_7 28 (by decide +kernel))
private def w202_8 : List Int := [1,-6,-6,-6,-6,-6,-6,1,-6,1,6,-1]
private theorem k202_8 : ClosedSkeleton12 w202_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket202 : List (List Int) := [w202_0,w202_1,w202_2,w202_3,w202_4,w202_5,w202_6,w202_7,w202_8]
private theorem cov202 : dfaShardWords suffix202 6 = bucket202 := by decide +kernel
theorem close202 (v : List Int) (hv : v ∈ dfaShardWords suffix202 6) : ClosedSkeleton12 v := by
  rw [cov202] at hv
  simp only [bucket202,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k202_0
  · exact hv.symm ▸ k202_1
  · exact hv.symm ▸ k202_2
  · exact hv.symm ▸ k202_3
  · exact hv.symm ▸ k202_4
  · exact hv.symm ▸ k202_5
  · exact hv.symm ▸ k202_6
  · exact hv.symm ▸ k202_7
  · exact hv.symm ▸ k202_8
#print axioms close202
end AK3.Cost13.Batch
