import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix307 : List Int := [-6,1,1,6,1,1]
private def w307_0 : List Int := [-6,1,6,-1,-1,-1,-6,1,1,6,1,1]
private theorem k307_0 : ClosedSkeleton12 w307_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w307_1 : List Int := [6,6,1,6,-1,-1,-6,1,1,6,1,1]
private theorem k307_1 : ClosedSkeleton12 w307_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w307_2 : List Int := [-1,-6,-1,-6,-6,-1,-6,1,1,6,1,1]
private theorem k307_2 : ClosedSkeleton12 w307_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w307_3 : List Int := [1,1,-6,-1,6,-1,-6,1,1,6,1,1]
private theorem k307_3 : ClosedSkeleton12 w307_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w307_4 : List Int := [-6,1,6,1,1,1,-6,1,1,6,1,1]
private theorem k307_4 : ClosedSkeleton12 w307_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w307_5 : List Int := [6,6,1,6,1,1,-6,1,1,6,1,1]
private theorem k307_5 : ClosedSkeleton12 w307_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w307_6 : List Int := [-1,-6,-1,-6,-6,1,-6,1,1,6,1,1]
private theorem k307_6 : ClosedSkeleton12 w307_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w307_7 : List Int := [1,1,-6,-1,6,1,-6,1,1,6,1,1]
private theorem k307_7 : ClosedSkeleton12 w307_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w307_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w307_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w307_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w307_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w307_7 28 (by decide +kernel))
private def w307_8 : List Int := [6,-1,-1,-6,-1,-6,-6,1,1,6,1,1]
private theorem k307_8 : ClosedSkeleton12 w307_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w307_9 : List Int := [-1,-6,1,1,-6,-6,-6,1,1,6,1,1]
private theorem k307_9 : ClosedSkeleton12 w307_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket307 : List (List Int) := [w307_0,w307_1,w307_2,w307_3,w307_4,w307_5,w307_6,w307_7,w307_8,w307_9]
private theorem cov307 : dfaShardWords suffix307 6 = bucket307 := by decide +kernel
theorem close307 (v : List Int) (hv : v ∈ dfaShardWords suffix307 6) : ClosedSkeleton12 v := by
  rw [cov307] at hv
  simp only [bucket307,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k307_0
  · exact hv.symm ▸ k307_1
  · exact hv.symm ▸ k307_2
  · exact hv.symm ▸ k307_3
  · exact hv.symm ▸ k307_4
  · exact hv.symm ▸ k307_5
  · exact hv.symm ▸ k307_6
  · exact hv.symm ▸ k307_7
  · exact hv.symm ▸ k307_8
  · exact hv.symm ▸ k307_9
#print axioms close307
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix308 : List Int := [6,1,1,6,1,1]
private def w308_0 : List Int := [-6,1,-6,-1,-1,-1,6,1,1,6,1,1]
private theorem k308_0 : ClosedSkeleton12 w308_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w308_1 : List Int := [1,6,1,-6,-6,-1,6,1,1,6,1,1]
private theorem k308_1 : ClosedSkeleton12 w308_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w308_2 : List Int := [-1,-1,6,1,6,-1,6,1,1,6,1,1]
private theorem k308_2 : ClosedSkeleton12 w308_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w308_3 : List Int := [-6,1,-6,1,1,1,6,1,1,6,1,1]
private theorem k308_3 : ClosedSkeleton12 w308_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w308_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w308_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w308_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w308_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w308_3 28 (by decide +kernel))
private def w308_4 : List Int := [-6,-6,1,-6,1,1,6,1,1,6,1,1]
private theorem k308_4 : ClosedSkeleton12 w308_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w308_5 : List Int := [1,1,6,-1,-6,1,6,1,1,6,1,1]
private theorem k308_5 : ClosedSkeleton12 w308_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w308_6 : List Int := [1,6,-1,-6,-6,1,6,1,1,6,1,1]
private theorem k308_6 : ClosedSkeleton12 w308_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w308_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w308_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w308_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w308_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w308_6 28 (by decide +kernel))
private def w308_7 : List Int := [-1,-1,6,-1,6,1,6,1,1,6,1,1]
private theorem k308_7 : ClosedSkeleton12 w308_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w308_8 : List Int := [-1,6,-1,6,6,1,6,1,1,6,1,1]
private theorem k308_8 : ClosedSkeleton12 w308_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w308_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w308_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w308_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w308_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w308_8 28 (by decide +kernel))
private def w308_9 : List Int := [-6,-1,-1,6,-1,6,6,1,1,6,1,1]
private theorem k308_9 : ClosedSkeleton12 w308_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w308_10 : List Int := [-6,-1,-1,6,1,6,6,1,1,6,1,1]
private theorem k308_10 : ClosedSkeleton12 w308_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w308_11 : List Int := [-1,-6,1,1,6,6,6,1,1,6,1,1]
private theorem k308_11 : ClosedSkeleton12 w308_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket308 : List (List Int) := [w308_0,w308_1,w308_2,w308_3,w308_4,w308_5,w308_6,w308_7,w308_8,w308_9,w308_10,w308_11]
private theorem cov308 : dfaShardWords suffix308 6 = bucket308 := by decide +kernel
theorem close308 (v : List Int) (hv : v ∈ dfaShardWords suffix308 6) : ClosedSkeleton12 v := by
  rw [cov308] at hv
  simp only [bucket308,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k308_0
  · exact hv.symm ▸ k308_1
  · exact hv.symm ▸ k308_2
  · exact hv.symm ▸ k308_3
  · exact hv.symm ▸ k308_4
  · exact hv.symm ▸ k308_5
  · exact hv.symm ▸ k308_6
  · exact hv.symm ▸ k308_7
  · exact hv.symm ▸ k308_8
  · exact hv.symm ▸ k308_9
  · exact hv.symm ▸ k308_10
  · exact hv.symm ▸ k308_11
#print axioms close308
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix309 : List Int := [-1,-6,1,6,1,1]
private def w309_0 : List Int := [-6,-6,-6,-1,-1,-1,-1,-6,1,6,1,1]
private theorem k309_0 : ClosedSkeleton12 w309_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w309_1 : List Int := [6,6,6,-1,-1,-1,-1,-6,1,6,1,1]
private theorem k309_1 : ClosedSkeleton12 w309_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w309_2 : List Int := [-6,-1,-6,-6,-1,-1,-1,-6,1,6,1,1]
private theorem k309_2 : ClosedSkeleton12 w309_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w309_3 : List Int := [-1,-1,-6,-6,-6,-1,-1,-6,1,6,1,1]
private theorem k309_3 : ClosedSkeleton12 w309_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w309_4 : List Int := [1,6,6,-1,6,-1,-1,-6,1,6,1,1]
private theorem k309_4 : ClosedSkeleton12 w309_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w309_5 : List Int := [1,6,6,1,6,-1,-1,-6,1,6,1,1]
private theorem k309_5 : ClosedSkeleton12 w309_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w309_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w309_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w309_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w309_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w309_5 28 (by decide +kernel))
private def w309_6 : List Int := [-1,-1,6,6,6,-1,-1,-6,1,6,1,1]
private theorem k309_6 : ClosedSkeleton12 w309_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w309_7 : List Int := [6,-1,-6,-1,-1,-6,-1,-6,1,6,1,1]
private theorem k309_7 : ClosedSkeleton12 w309_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w309_8 : List Int := [6,-1,6,-1,-1,-6,-1,-6,1,6,1,1]
private theorem k309_8 : ClosedSkeleton12 w309_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w309_9 : List Int := [-6,-6,-1,-6,1,-6,-1,-6,1,6,1,1]
private theorem k309_9 : ClosedSkeleton12 w309_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w309_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w309_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w309_9 16 (by decide +kernel))
  · rw [h]
    right; left
    change testPairs (readPairs w309_9 22 gates3 roots3) links3 = false
    have hp : readPairs w309_9 22 gates3 roots3 = [(code 29,code 28),(code 31,code 35),(code 39,code 46),(code 32,code 31),(code 44,code 33),(code 13,code 49),(code 49,code 37),(code 25,code 38),(code 19,code 32),(code 50,code 25),(code 57,code 14),(code 43,code 9),(code 9,code 6),(code 36,code 58),(code 4,code 50),(code 46,code 36),(code 23,code 55),(code 30,code 29)] := by decide +kernel
    rw [hp] <;> decide +kernel
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w309_9 28 (by decide +kernel))
private def w309_10 : List Int := [-6,-6,-1,6,1,-6,-1,-6,1,6,1,1]
private theorem k309_10 : ClosedSkeleton12 w309_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w309_11 : List Int := [-6,-1,-1,-1,-6,-6,-1,-6,1,6,1,1]
private theorem k309_11 : ClosedSkeleton12 w309_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w309_12 : List Int := [-6,1,1,1,-6,-6,-1,-6,1,6,1,1]
private theorem k309_12 : ClosedSkeleton12 w309_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w309_13 : List Int := [1,1,-6,1,-6,-6,-1,-6,1,6,1,1]
private theorem k309_13 : ClosedSkeleton12 w309_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w309_14 : List Int := [6,-1,-1,-1,6,6,-1,-6,1,6,1,1]
private theorem k309_14 : ClosedSkeleton12 w309_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w309_15 : List Int := [6,1,1,1,6,6,-1,-6,1,6,1,1]
private theorem k309_15 : ClosedSkeleton12 w309_15 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w309_15 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w309_15 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w309_15 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w309_15 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w309_15 28 (by decide +kernel))
def bucket309 : List (List Int) := [w309_0,w309_1,w309_2,w309_3,w309_4,w309_5,w309_6,w309_7,w309_8,w309_9,w309_10,w309_11,w309_12,w309_13,w309_14,w309_15]
private theorem cov309 : dfaShardWords suffix309 6 = bucket309 := by decide +kernel
theorem close309 (v : List Int) (hv : v ∈ dfaShardWords suffix309 6) : ClosedSkeleton12 v := by
  rw [cov309] at hv
  simp only [bucket309,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k309_0
  · exact hv.symm ▸ k309_1
  · exact hv.symm ▸ k309_2
  · exact hv.symm ▸ k309_3
  · exact hv.symm ▸ k309_4
  · exact hv.symm ▸ k309_5
  · exact hv.symm ▸ k309_6
  · exact hv.symm ▸ k309_7
  · exact hv.symm ▸ k309_8
  · exact hv.symm ▸ k309_9
  · exact hv.symm ▸ k309_10
  · exact hv.symm ▸ k309_11
  · exact hv.symm ▸ k309_12
  · exact hv.symm ▸ k309_13
  · exact hv.symm ▸ k309_14
  · exact hv.symm ▸ k309_15
#print axioms close309
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix310 : List Int := [1,-6,1,6,1,1]
private def w310_0 : List Int := [-6,-1,-6,-6,1,1,1,-6,1,6,1,1]
private theorem k310_0 : ClosedSkeleton12 w310_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w310_1 : List Int := [-1,6,6,1,6,1,1,-6,1,6,1,1]
private theorem k310_1 : ClosedSkeleton12 w310_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w310_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w310_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w310_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w310_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w310_1 28 (by decide +kernel))
private def w310_2 : List Int := [1,6,-1,-1,-1,-6,1,-6,1,6,1,1]
private theorem k310_2 : ClosedSkeleton12 w310_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w310_3 : List Int := [-6,-6,1,6,-1,-6,1,-6,1,6,1,1]
private theorem k310_3 : ClosedSkeleton12 w310_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w310_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w310_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w310_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w310_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w310_3 28 (by decide +kernel))
private def w310_4 : List Int := [1,6,1,1,1,-6,1,-6,1,6,1,1]
private theorem k310_4 : ClosedSkeleton12 w310_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w310_5 : List Int := [6,1,6,1,1,-6,1,-6,1,6,1,1]
private theorem k310_5 : ClosedSkeleton12 w310_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w310_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w310_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w310_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w310_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w310_5 28 (by decide +kernel))
private def w310_6 : List Int := [-1,-1,-6,-1,-6,-6,1,-6,1,6,1,1]
private theorem k310_6 : ClosedSkeleton12 w310_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w310_7 : List Int := [-1,-1,-6,1,-6,-6,1,-6,1,6,1,1]
private theorem k310_7 : ClosedSkeleton12 w310_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w310_8 : List Int := [1,-6,-1,-1,-1,6,1,-6,1,6,1,1]
private theorem k310_8 : ClosedSkeleton12 w310_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w310_9 : List Int := [1,-6,1,1,1,6,1,-6,1,6,1,1]
private theorem k310_9 : ClosedSkeleton12 w310_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket310 : List (List Int) := [w310_0,w310_1,w310_2,w310_3,w310_4,w310_5,w310_6,w310_7,w310_8,w310_9]
private theorem cov310 : dfaShardWords suffix310 6 = bucket310 := by decide +kernel
theorem close310 (v : List Int) (hv : v ∈ dfaShardWords suffix310 6) : ClosedSkeleton12 v := by
  rw [cov310] at hv
  simp only [bucket310,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k310_0
  · exact hv.symm ▸ k310_1
  · exact hv.symm ▸ k310_2
  · exact hv.symm ▸ k310_3
  · exact hv.symm ▸ k310_4
  · exact hv.symm ▸ k310_5
  · exact hv.symm ▸ k310_6
  · exact hv.symm ▸ k310_7
  · exact hv.symm ▸ k310_8
  · exact hv.symm ▸ k310_9
#print axioms close310
end AK3.Cost13.Batch
