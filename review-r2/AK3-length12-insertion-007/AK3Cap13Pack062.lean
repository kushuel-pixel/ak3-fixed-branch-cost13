import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix251 : List Int := [6,6,1,1,1,1]
private def w251_0 : List Int := [-6,-6,1,6,1,1,6,6,1,1,1,1]
private theorem k251_0 : ClosedSkeleton12 w251_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w251_1 : List Int := [-1,6,-1,-6,-6,1,6,6,1,1,1,1]
private theorem k251_1 : ClosedSkeleton12 w251_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w251_2 : List Int := [1,1,6,-1,6,1,6,6,1,1,1,1]
private theorem k251_2 : ClosedSkeleton12 w251_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w251_3 : List Int := [-1,-1,-1,-1,-1,6,6,6,1,1,1,1]
private theorem k251_3 : ClosedSkeleton12 w251_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w251_4 : List Int := [-6,1,1,6,-1,6,6,6,1,1,1,1]
private theorem k251_4 : ClosedSkeleton12 w251_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w251_5 : List Int := [1,-6,-1,-1,6,6,6,6,1,1,1,1]
private theorem k251_5 : ClosedSkeleton12 w251_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w251_6 : List Int := [1,-6,1,1,6,6,6,6,1,1,1,1]
private theorem k251_6 : ClosedSkeleton12 w251_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket251 : List (List Int) := [w251_0,w251_1,w251_2,w251_3,w251_4,w251_5,w251_6]
private theorem cov251 : dfaShardWords suffix251 6 = bucket251 := by decide +kernel
theorem close251 (v : List Int) (hv : v ∈ dfaShardWords suffix251 6) : ClosedSkeleton12 v := by
  rw [cov251] at hv
  simp only [bucket251,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k251_0
  · exact hv.symm ▸ k251_1
  · exact hv.symm ▸ k251_2
  · exact hv.symm ▸ k251_3
  · exact hv.symm ▸ k251_4
  · exact hv.symm ▸ k251_5
  · exact hv.symm ▸ k251_6
#print axioms close251
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix252 : List Int := [-1,-1,-6,1,1,1]
private def w252_0 : List Int := [-1,6,1,-6,-1,-1,-1,-1,-6,1,1,1]
private theorem k252_0 : ClosedSkeleton12 w252_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w252_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w252_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w252_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w252_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w252_0 28 (by decide +kernel))
private def w252_1 : List Int := [-1,6,1,6,-1,-1,-1,-1,-6,1,1,1]
private theorem k252_1 : ClosedSkeleton12 w252_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w252_2 : List Int := [6,6,1,1,-6,-1,-1,-1,-6,1,1,1]
private theorem k252_2 : ClosedSkeleton12 w252_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w252_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w252_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w252_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w252_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w252_2 28 (by decide +kernel))
private def w252_3 : List Int := [-1,-1,-1,-1,6,-1,-1,-1,-6,1,1,1]
private theorem k252_3 : ClosedSkeleton12 w252_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w252_4 : List Int := [-6,1,1,6,6,-1,-1,-1,-6,1,1,1]
private theorem k252_4 : ClosedSkeleton12 w252_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w252_5 : List Int := [6,1,6,-1,-1,-6,-1,-1,-6,1,1,1]
private theorem k252_5 : ClosedSkeleton12 w252_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w252_6 : List Int := [-6,-6,1,6,1,-6,-1,-1,-6,1,1,1]
private theorem k252_6 : ClosedSkeleton12 w252_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w252_7 : List Int := [-1,6,-1,-6,-6,-6,-1,-1,-6,1,1,1]
private theorem k252_7 : ClosedSkeleton12 w252_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w252_8 : List Int := [6,1,-6,-1,-1,6,-1,-1,-6,1,1,1]
private theorem k252_8 : ClosedSkeleton12 w252_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w252_9 : List Int := [6,6,1,-6,-1,6,-1,-1,-6,1,1,1]
private theorem k252_9 : ClosedSkeleton12 w252_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w252_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w252_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w252_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w252_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w252_9 28 (by decide +kernel))
private def w252_10 : List Int := [-6,1,-6,1,1,6,-1,-1,-6,1,1,1]
private theorem k252_10 : ClosedSkeleton12 w252_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w252_11 : List Int := [-6,-6,1,-6,1,6,-1,-1,-6,1,1,1]
private theorem k252_11 : ClosedSkeleton12 w252_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w252_12 : List Int := [-1,-1,6,-1,6,6,-1,-1,-6,1,1,1]
private theorem k252_12 : ClosedSkeleton12 w252_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w252_13 : List Int := [-1,6,-1,6,6,6,-1,-1,-6,1,1,1]
private theorem k252_13 : ClosedSkeleton12 w252_13 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w252_13 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w252_13 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w252_13 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w252_13 22 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w252_13 28 gates3 roots3) links3 (by decide +kernel)))
def bucket252 : List (List Int) := [w252_0,w252_1,w252_2,w252_3,w252_4,w252_5,w252_6,w252_7,w252_8,w252_9,w252_10,w252_11,w252_12,w252_13]
private theorem cov252 : dfaShardWords suffix252 6 = bucket252 := by decide +kernel
theorem close252 (v : List Int) (hv : v ∈ dfaShardWords suffix252 6) : ClosedSkeleton12 v := by
  rw [cov252] at hv
  simp only [bucket252,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k252_0
  · exact hv.symm ▸ k252_1
  · exact hv.symm ▸ k252_2
  · exact hv.symm ▸ k252_3
  · exact hv.symm ▸ k252_4
  · exact hv.symm ▸ k252_5
  · exact hv.symm ▸ k252_6
  · exact hv.symm ▸ k252_7
  · exact hv.symm ▸ k252_8
  · exact hv.symm ▸ k252_9
  · exact hv.symm ▸ k252_10
  · exact hv.symm ▸ k252_11
  · exact hv.symm ▸ k252_12
  · exact hv.symm ▸ k252_13
#print axioms close252
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix253 : List Int := [-6,-1,-6,1,1,1]
private def w253_0 : List Int := [-6,1,1,-6,-1,-1,-6,-1,-6,1,1,1]
private theorem k253_0 : ClosedSkeleton12 w253_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w253_1 : List Int := [1,1,-6,-6,-1,-1,-6,-1,-6,1,1,1]
private theorem k253_1 : ClosedSkeleton12 w253_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w253_2 : List Int := [1,6,1,1,-6,-1,-6,-1,-6,1,1,1]
private theorem k253_2 : ClosedSkeleton12 w253_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w253_3 : List Int := [6,1,6,1,-6,-1,-6,-1,-6,1,1,1]
private theorem k253_3 : ClosedSkeleton12 w253_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w253_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w253_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w253_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w253_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w253_3 28 (by decide +kernel))
private def w253_4 : List Int := [-6,1,-6,-1,6,-1,-6,-1,-6,1,1,1]
private theorem k253_4 : ClosedSkeleton12 w253_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w253_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w253_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w253_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w253_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w253_4 28 (by decide +kernel))
private def w253_5 : List Int := [6,1,-6,1,6,-1,-6,-1,-6,1,1,1]
private theorem k253_5 : ClosedSkeleton12 w253_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w253_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w253_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w253_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w253_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w253_5 28 (by decide +kernel))
private def w253_6 : List Int := [6,6,-1,6,6,1,-6,-1,-6,1,1,1]
private theorem k253_6 : ClosedSkeleton12 w253_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w253_7 : List Int := [-1,6,6,6,6,1,-6,-1,-6,1,1,1]
private theorem k253_7 : ClosedSkeleton12 w253_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w253_8 : List Int := [1,1,6,-1,-1,-6,-6,-1,-6,1,1,1]
private theorem k253_8 : ClosedSkeleton12 w253_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w253_9 : List Int := [1,6,-1,-6,-1,-6,-6,-1,-6,1,1,1]
private theorem k253_9 : ClosedSkeleton12 w253_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w253_10 : List Int := [-6,-1,6,6,1,-6,-6,-1,-6,1,1,1]
private theorem k253_10 : ClosedSkeleton12 w253_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w253_11 : List Int := [-1,-6,-6,1,-6,-6,-6,-1,-6,1,1,1]
private theorem k253_11 : ClosedSkeleton12 w253_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket253 : List (List Int) := [w253_0,w253_1,w253_2,w253_3,w253_4,w253_5,w253_6,w253_7,w253_8,w253_9,w253_10,w253_11]
private theorem cov253 : dfaShardWords suffix253 6 = bucket253 := by decide +kernel
theorem close253 (v : List Int) (hv : v ∈ dfaShardWords suffix253 6) : ClosedSkeleton12 v := by
  rw [cov253] at hv
  simp only [bucket253,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k253_0
  · exact hv.symm ▸ k253_1
  · exact hv.symm ▸ k253_2
  · exact hv.symm ▸ k253_3
  · exact hv.symm ▸ k253_4
  · exact hv.symm ▸ k253_5
  · exact hv.symm ▸ k253_6
  · exact hv.symm ▸ k253_7
  · exact hv.symm ▸ k253_8
  · exact hv.symm ▸ k253_9
  · exact hv.symm ▸ k253_10
  · exact hv.symm ▸ k253_11
#print axioms close253
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix254 : List Int := [6,-1,-6,1,1,1]
private def w254_0 : List Int := [-6,1,1,-6,-1,-1,6,-1,-6,1,1,1]
private theorem k254_0 : ClosedSkeleton12 w254_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w254_1 : List Int := [1,1,-6,-6,-1,-1,6,-1,-6,1,1,1]
private theorem k254_1 : ClosedSkeleton12 w254_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w254_2 : List Int := [1,6,1,1,-6,-1,6,-1,-6,1,1,1]
private theorem k254_2 : ClosedSkeleton12 w254_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w254_3 : List Int := [6,1,6,1,-6,-1,6,-1,-6,1,1,1]
private theorem k254_3 : ClosedSkeleton12 w254_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w254_4 : List Int := [-6,1,-6,-1,6,-1,6,-1,-6,1,1,1]
private theorem k254_4 : ClosedSkeleton12 w254_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w254_5 : List Int := [6,1,-6,1,6,-1,6,-1,-6,1,1,1]
private theorem k254_5 : ClosedSkeleton12 w254_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w254_6 : List Int := [6,6,-1,6,6,1,6,-1,-6,1,1,1]
private theorem k254_6 : ClosedSkeleton12 w254_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w254_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w254_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w254_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w254_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w254_6 28 (by decide +kernel))
private def w254_7 : List Int := [-1,6,6,6,6,1,6,-1,-6,1,1,1]
private theorem k254_7 : ClosedSkeleton12 w254_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w254_8 : List Int := [1,1,6,-1,-1,6,6,-1,-6,1,1,1]
private theorem k254_8 : ClosedSkeleton12 w254_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w254_9 : List Int := [1,6,-1,-6,-1,6,6,-1,-6,1,1,1]
private theorem k254_9 : ClosedSkeleton12 w254_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w254_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w254_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w254_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w254_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w254_9 28 (by decide +kernel))
private def w254_10 : List Int := [-6,-1,6,6,1,6,6,-1,-6,1,1,1]
private theorem k254_10 : ClosedSkeleton12 w254_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w254_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w254_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w254_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w254_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w254_10 28 (by decide +kernel))
private def w254_11 : List Int := [-1,-6,-6,1,6,6,6,-1,-6,1,1,1]
private theorem k254_11 : ClosedSkeleton12 w254_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket254 : List (List Int) := [w254_0,w254_1,w254_2,w254_3,w254_4,w254_5,w254_6,w254_7,w254_8,w254_9,w254_10,w254_11]
private theorem cov254 : dfaShardWords suffix254 6 = bucket254 := by decide +kernel
theorem close254 (v : List Int) (hv : v ∈ dfaShardWords suffix254 6) : ClosedSkeleton12 v := by
  rw [cov254] at hv
  simp only [bucket254,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k254_0
  · exact hv.symm ▸ k254_1
  · exact hv.symm ▸ k254_2
  · exact hv.symm ▸ k254_3
  · exact hv.symm ▸ k254_4
  · exact hv.symm ▸ k254_5
  · exact hv.symm ▸ k254_6
  · exact hv.symm ▸ k254_7
  · exact hv.symm ▸ k254_8
  · exact hv.symm ▸ k254_9
  · exact hv.symm ▸ k254_10
  · exact hv.symm ▸ k254_11
#print axioms close254
end AK3.Cost13.Batch
