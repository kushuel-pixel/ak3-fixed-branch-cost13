import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix952 : List Int := [1,6,-1,6,6,6]
private def w952_0 : List Int := [-6,1,1,1,1,1,1,6,-1,6,6,6]
private theorem k952_0 : ClosedSkeleton12 w952_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w952_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w952_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w952_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w952_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w952_0 28 (by decide +kernel))
private def w952_1 : List Int := [1,1,-6,1,1,1,1,6,-1,6,6,6]
private theorem k952_1 : ClosedSkeleton12 w952_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w952_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w952_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w952_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w952_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w952_1 28 (by decide +kernel))
private def w952_2 : List Int := [1,-6,-6,-6,1,-6,1,6,-1,6,6,6]
private theorem k952_2 : ClosedSkeleton12 w952_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w952_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w952_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w952_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w952_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w952_2 28 (by decide +kernel))
private def w952_3 : List Int := [1,6,6,6,1,-6,1,6,-1,6,6,6]
private theorem k952_3 : ClosedSkeleton12 w952_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w952_4 : List Int := [-1,6,-1,-1,-1,6,1,6,-1,6,6,6]
private theorem k952_4 : ClosedSkeleton12 w952_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w952_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w952_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w952_4 16 (by decide +kernel))
  · rw [h]
    right; left
    change testPairs (readPairs w952_4 22 gates3 roots3) links3 = false
    have hp : readPairs w952_4 22 gates3 roots3 = [(code 10,code 33),(code 4,code 46),(code 8,code 30),(code 20,code 19),(code 32,code 31),(code 54,code 53),(code 2,code 14),(code 39,code 32),(code 53,code 13),(code 56,code 4),(code 50,code 25),(code 21,code 47),(code 52,code 55),(code 19,code 50),(code 47,code 43),(code 45,code 39),(code 46,code 36),(code 17,code 8)] := by decide +kernel
    rw [hp] <;> decide +kernel
  · rw [h]
    exact Or.inl (rejects_sound w952_4 28 (by decide +kernel))
private def w952_5 : List Int := [-1,6,1,1,1,6,1,6,-1,6,6,6]
private theorem k952_5 : ClosedSkeleton12 w952_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w952_6 : List Int := [-6,-6,-6,-1,6,6,1,6,-1,6,6,6]
private theorem k952_6 : ClosedSkeleton12 w952_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w952_7 : List Int := [6,6,6,-1,6,6,1,6,-1,6,6,6]
private theorem k952_7 : ClosedSkeleton12 w952_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w952_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w952_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w952_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w952_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w952_7 28 (by decide +kernel))
def bucket952 : List (List Int) := [w952_0,w952_1,w952_2,w952_3,w952_4,w952_5,w952_6,w952_7]
private theorem cov952 : dfaShardWords suffix952 6 = bucket952 := by decide +kernel
theorem close952 (v : List Int) (hv : v ∈ dfaShardWords suffix952 6) : ClosedSkeleton12 v := by
  rw [cov952] at hv
  simp only [bucket952,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k952_0
  · exact hv.symm ▸ k952_1
  · exact hv.symm ▸ k952_2
  · exact hv.symm ▸ k952_3
  · exact hv.symm ▸ k952_4
  · exact hv.symm ▸ k952_5
  · exact hv.symm ▸ k952_6
  · exact hv.symm ▸ k952_7
#print axioms close952
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix953 : List Int := [6,6,-1,6,6,6]
private def w953_0 : List Int := [6,1,1,-6,-1,-1,6,6,-1,6,6,6]
private theorem k953_0 : ClosedSkeleton12 w953_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w953_1 : List Int := [6,1,1,6,-1,-1,6,6,-1,6,6,6]
private theorem k953_1 : ClosedSkeleton12 w953_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w953_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w953_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w953_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w953_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w953_1 28 (by decide +kernel))
private def w953_2 : List Int := [1,6,-1,-1,-6,-1,6,6,-1,6,6,6]
private theorem k953_2 : ClosedSkeleton12 w953_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w953_3 : List Int := [-6,1,-6,1,6,-1,6,6,-1,6,6,6]
private theorem k953_3 : ClosedSkeleton12 w953_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w953_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w953_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w953_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w953_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w953_3 28 (by decide +kernel))
private def w953_4 : List Int := [-6,-6,-1,-6,-6,1,6,6,-1,6,6,6]
private theorem k953_4 : ClosedSkeleton12 w953_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w953_5 : List Int := [-6,-6,-1,6,6,1,6,6,-1,6,6,6]
private theorem k953_5 : ClosedSkeleton12 w953_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w953_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w953_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w953_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w953_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w953_5 28 (by decide +kernel))
private def w953_6 : List Int := [1,-6,-1,6,-1,6,6,6,-1,6,6,6]
private theorem k953_6 : ClosedSkeleton12 w953_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w953_7 : List Int := [1,-6,1,6,-1,6,6,6,-1,6,6,6]
private theorem k953_7 : ClosedSkeleton12 w953_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w953_8 : List Int := [-6,-1,-6,-6,1,6,6,6,-1,6,6,6]
private theorem k953_8 : ClosedSkeleton12 w953_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w953_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w953_8 10 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (rejects_sound w953_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w953_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w953_8 28 (by decide +kernel))
private def w953_9 : List Int := [-1,6,6,1,6,6,6,6,-1,6,6,6]
private theorem k953_9 : ClosedSkeleton12 w953_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket953 : List (List Int) := [w953_0,w953_1,w953_2,w953_3,w953_4,w953_5,w953_6,w953_7,w953_8,w953_9]
private theorem cov953 : dfaShardWords suffix953 6 = bucket953 := by decide +kernel
theorem close953 (v : List Int) (hv : v ∈ dfaShardWords suffix953 6) : ClosedSkeleton12 v := by
  rw [cov953] at hv
  simp only [bucket953,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k953_0
  · exact hv.symm ▸ k953_1
  · exact hv.symm ▸ k953_2
  · exact hv.symm ▸ k953_3
  · exact hv.symm ▸ k953_4
  · exact hv.symm ▸ k953_5
  · exact hv.symm ▸ k953_6
  · exact hv.symm ▸ k953_7
  · exact hv.symm ▸ k953_8
  · exact hv.symm ▸ k953_9
#print axioms close953
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix954 : List Int := [1,1,1,6,6,6]
private def w954_0 : List Int := [6,1,6,-1,-6,1,1,1,1,6,6,6]
private theorem k954_0 : ClosedSkeleton12 w954_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w954_1 : List Int := [1,-6,-1,-1,6,1,1,1,1,6,6,6]
private theorem k954_1 : ClosedSkeleton12 w954_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w954_2 : List Int := [1,-6,1,1,6,1,1,1,1,6,6,6]
private theorem k954_2 : ClosedSkeleton12 w954_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w954_3 : List Int := [-1,6,1,-6,-1,-6,1,1,1,6,6,6]
private theorem k954_3 : ClosedSkeleton12 w954_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w954_4 : List Int := [-1,6,1,6,-1,-6,1,1,1,6,6,6]
private theorem k954_4 : ClosedSkeleton12 w954_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w954_5 : List Int := [1,6,-1,-6,1,-6,1,1,1,6,6,6]
private theorem k954_5 : ClosedSkeleton12 w954_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w954_6 : List Int := [6,6,1,1,-6,-6,1,1,1,6,6,6]
private theorem k954_6 : ClosedSkeleton12 w954_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w954_7 : List Int := [-6,-1,-1,-1,-1,6,1,1,1,6,6,6]
private theorem k954_7 : ClosedSkeleton12 w954_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket954 : List (List Int) := [w954_0,w954_1,w954_2,w954_3,w954_4,w954_5,w954_6,w954_7]
private theorem cov954 : dfaShardWords suffix954 6 = bucket954 := by decide +kernel
theorem close954 (v : List Int) (hv : v ∈ dfaShardWords suffix954 6) : ClosedSkeleton12 v := by
  rw [cov954] at hv
  simp only [bucket954,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k954_0
  · exact hv.symm ▸ k954_1
  · exact hv.symm ▸ k954_2
  · exact hv.symm ▸ k954_3
  · exact hv.symm ▸ k954_4
  · exact hv.symm ▸ k954_5
  · exact hv.symm ▸ k954_6
  · exact hv.symm ▸ k954_7
#print axioms close954
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix955 : List Int := [-6,1,1,6,6,6]
private def w955_0 : List Int := [-6,-6,-1,-6,-1,-1,-6,1,1,6,6,6]
private theorem k955_0 : ClosedSkeleton12 w955_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w955_1 : List Int := [-6,-6,-1,6,-1,-1,-6,1,1,6,6,6]
private theorem k955_1 : ClosedSkeleton12 w955_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w955_2 : List Int := [-1,-1,6,1,-6,-1,-6,1,1,6,6,6]
private theorem k955_2 : ClosedSkeleton12 w955_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w955_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w955_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w955_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w955_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w955_2 28 (by decide +kernel))
private def w955_3 : List Int := [6,1,-6,-6,-6,-1,-6,1,1,6,6,6]
private theorem k955_3 : ClosedSkeleton12 w955_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w955_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w955_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w955_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w955_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w955_3 28 (by decide +kernel))
private def w955_4 : List Int := [1,6,1,6,6,-1,-6,1,1,6,6,6]
private theorem k955_4 : ClosedSkeleton12 w955_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w955_5 : List Int := [6,1,6,6,6,-1,-6,1,1,6,6,6]
private theorem k955_5 : ClosedSkeleton12 w955_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w955_6 : List Int := [6,-1,-6,-6,-6,1,-6,1,1,6,6,6]
private theorem k955_6 : ClosedSkeleton12 w955_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w955_7 : List Int := [6,-1,6,6,6,1,-6,1,1,6,6,6]
private theorem k955_7 : ClosedSkeleton12 w955_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w955_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w955_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w955_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w955_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w955_7 28 (by decide +kernel))
private def w955_8 : List Int := [6,6,-1,-1,-1,-6,-6,1,1,6,6,6]
private theorem k955_8 : ClosedSkeleton12 w955_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w955_9 : List Int := [-1,6,6,-1,-1,-6,-6,1,1,6,6,6]
private theorem k955_9 : ClosedSkeleton12 w955_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w955_10 : List Int := [6,6,1,1,1,-6,-6,1,1,6,6,6]
private theorem k955_10 : ClosedSkeleton12 w955_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w955_11 : List Int := [1,1,6,6,1,-6,-6,1,1,6,6,6]
private theorem k955_11 : ClosedSkeleton12 w955_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w955_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w955_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w955_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w955_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w955_11 28 gates3 roots3) links3 (by decide +kernel)))
private def w955_12 : List Int := [-6,-1,6,1,-6,-6,-6,1,1,6,6,6]
private theorem k955_12 : ClosedSkeleton12 w955_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket955 : List (List Int) := [w955_0,w955_1,w955_2,w955_3,w955_4,w955_5,w955_6,w955_7,w955_8,w955_9,w955_10,w955_11,w955_12]
private theorem cov955 : dfaShardWords suffix955 6 = bucket955 := by decide +kernel
theorem close955 (v : List Int) (hv : v ∈ dfaShardWords suffix955 6) : ClosedSkeleton12 v := by
  rw [cov955] at hv
  simp only [bucket955,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k955_0
  · exact hv.symm ▸ k955_1
  · exact hv.symm ▸ k955_2
  · exact hv.symm ▸ k955_3
  · exact hv.symm ▸ k955_4
  · exact hv.symm ▸ k955_5
  · exact hv.symm ▸ k955_6
  · exact hv.symm ▸ k955_7
  · exact hv.symm ▸ k955_8
  · exact hv.symm ▸ k955_9
  · exact hv.symm ▸ k955_10
  · exact hv.symm ▸ k955_11
  · exact hv.symm ▸ k955_12
#print axioms close955
end AK3.Cost13.Batch
