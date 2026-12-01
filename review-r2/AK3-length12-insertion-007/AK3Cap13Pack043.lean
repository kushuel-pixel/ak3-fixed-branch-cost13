import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix175 : List Int := [-6,1,-6,-1,6,-1]
private def w175_0 : List Int := [-6,1,-6,-1,-1,-1,-6,1,-6,-1,6,-1]
private theorem k175_0 : ClosedSkeleton12 w175_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w175_1 : List Int := [1,6,1,-6,-6,-1,-6,1,-6,-1,6,-1]
private theorem k175_1 : ClosedSkeleton12 w175_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w175_2 : List Int := [-1,-1,6,1,6,-1,-6,1,-6,-1,6,-1]
private theorem k175_2 : ClosedSkeleton12 w175_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w175_3 : List Int := [-6,1,-6,1,1,1,-6,1,-6,-1,6,-1]
private theorem k175_3 : ClosedSkeleton12 w175_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w175_4 : List Int := [-6,-6,1,-6,1,1,-6,1,-6,-1,6,-1]
private theorem k175_4 : ClosedSkeleton12 w175_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w175_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w175_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w175_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w175_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w175_4 28 (by decide +kernel))
private def w175_5 : List Int := [1,1,6,-1,-6,1,-6,1,-6,-1,6,-1]
private theorem k175_5 : ClosedSkeleton12 w175_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w175_6 : List Int := [1,6,-1,-6,-6,1,-6,1,-6,-1,6,-1]
private theorem k175_6 : ClosedSkeleton12 w175_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w175_7 : List Int := [-1,-1,6,-1,6,1,-6,1,-6,-1,6,-1]
private theorem k175_7 : ClosedSkeleton12 w175_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w175_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w175_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w175_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w175_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w175_7 28 (by decide +kernel))
private def w175_8 : List Int := [-1,6,-1,6,6,1,-6,1,-6,-1,6,-1]
private theorem k175_8 : ClosedSkeleton12 w175_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w175_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w175_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w175_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w175_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w175_8 28 (by decide +kernel))
private def w175_9 : List Int := [1,1,6,6,-1,-6,-6,1,-6,-1,6,-1]
private theorem k175_9 : ClosedSkeleton12 w175_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w175_10 : List Int := [-1,6,6,1,1,-6,-6,1,-6,-1,6,-1]
private theorem k175_10 : ClosedSkeleton12 w175_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w175_11 : List Int := [-6,-6,-6,-6,1,-6,-6,1,-6,-1,6,-1]
private theorem k175_11 : ClosedSkeleton12 w175_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w175_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w175_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w175_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w175_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w175_11 28 (by decide +kernel))
private def w175_12 : List Int := [-6,1,6,-1,-6,-6,-6,1,-6,-1,6,-1]
private theorem k175_12 : ClosedSkeleton12 w175_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w175_13 : List Int := [-6,1,6,1,-6,-6,-6,1,-6,-1,6,-1]
private theorem k175_13 : ClosedSkeleton12 w175_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket175 : List (List Int) := [w175_0,w175_1,w175_2,w175_3,w175_4,w175_5,w175_6,w175_7,w175_8,w175_9,w175_10,w175_11,w175_12,w175_13]
private theorem cov175 : dfaShardWords suffix175 6 = bucket175 := by decide +kernel
theorem close175 (v : List Int) (hv : v ∈ dfaShardWords suffix175 6) : ClosedSkeleton12 v := by
  rw [cov175] at hv
  simp only [bucket175,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k175_0
  · exact hv.symm ▸ k175_1
  · exact hv.symm ▸ k175_2
  · exact hv.symm ▸ k175_3
  · exact hv.symm ▸ k175_4
  · exact hv.symm ▸ k175_5
  · exact hv.symm ▸ k175_6
  · exact hv.symm ▸ k175_7
  · exact hv.symm ▸ k175_8
  · exact hv.symm ▸ k175_9
  · exact hv.symm ▸ k175_10
  · exact hv.symm ▸ k175_11
  · exact hv.symm ▸ k175_12
  · exact hv.symm ▸ k175_13
#print axioms close175
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix176 : List Int := [6,1,-6,-1,6,-1]
private def w176_0 : List Int := [-1,-6,-1,-1,-1,-1,6,1,-6,-1,6,-1]
private theorem k176_0 : ClosedSkeleton12 w176_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w176_1 : List Int := [-1,-1,-1,-6,-1,-1,6,1,-6,-1,6,-1]
private theorem k176_1 : ClosedSkeleton12 w176_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w176_2 : List Int := [1,1,1,-6,-1,-1,6,1,-6,-1,6,-1]
private theorem k176_2 : ClosedSkeleton12 w176_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w176_3 : List Int := [-6,-6,-6,-1,-6,-1,6,1,-6,-1,6,-1]
private theorem k176_3 : ClosedSkeleton12 w176_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w176_4 : List Int := [6,6,6,-1,-6,-1,6,1,-6,-1,6,-1]
private theorem k176_4 : ClosedSkeleton12 w176_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w176_5 : List Int := [-6,-1,-6,-6,-6,-1,6,1,-6,-1,6,-1]
private theorem k176_5 : ClosedSkeleton12 w176_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w176_6 : List Int := [-6,-1,6,6,6,-1,6,1,-6,-1,6,-1]
private theorem k176_6 : ClosedSkeleton12 w176_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w176_7 : List Int := [6,-1,-1,-1,6,1,6,1,-6,-1,6,-1]
private theorem k176_7 : ClosedSkeleton12 w176_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w176_8 : List Int := [6,1,1,1,6,1,6,1,-6,-1,6,-1]
private theorem k176_8 : ClosedSkeleton12 w176_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w176_9 : List Int := [6,-1,-1,-6,-1,6,6,1,-6,-1,6,-1]
private theorem k176_9 : ClosedSkeleton12 w176_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w176_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w176_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w176_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w176_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w176_9 28 (by decide +kernel))
private def w176_10 : List Int := [-6,1,6,-1,6,6,6,1,-6,-1,6,-1]
private theorem k176_10 : ClosedSkeleton12 w176_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w176_11 : List Int := [-6,1,6,1,6,6,6,1,-6,-1,6,-1]
private theorem k176_11 : ClosedSkeleton12 w176_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w176_12 : List Int := [6,6,1,6,6,6,6,1,-6,-1,6,-1]
private theorem k176_12 : ClosedSkeleton12 w176_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w176_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w176_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w176_12 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w176_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w176_12 28 (by decide +kernel))
def bucket176 : List (List Int) := [w176_0,w176_1,w176_2,w176_3,w176_4,w176_5,w176_6,w176_7,w176_8,w176_9,w176_10,w176_11,w176_12]
private theorem cov176 : dfaShardWords suffix176 6 = bucket176 := by decide +kernel
theorem close176 (v : List Int) (hv : v ∈ dfaShardWords suffix176 6) : ClosedSkeleton12 v := by
  rw [cov176] at hv
  simp only [bucket176,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k176_0
  · exact hv.symm ▸ k176_1
  · exact hv.symm ▸ k176_2
  · exact hv.symm ▸ k176_3
  · exact hv.symm ▸ k176_4
  · exact hv.symm ▸ k176_5
  · exact hv.symm ▸ k176_6
  · exact hv.symm ▸ k176_7
  · exact hv.symm ▸ k176_8
  · exact hv.symm ▸ k176_9
  · exact hv.symm ▸ k176_10
  · exact hv.symm ▸ k176_11
  · exact hv.symm ▸ k176_12
#print axioms close176
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix177 : List Int := [-1,-6,-6,-1,6,-1]
private def w177_0 : List Int := [-1,-6,-1,-6,-1,-1,-1,-6,-6,-1,6,-1]
private theorem k177_0 : ClosedSkeleton12 w177_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w177_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w177_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w177_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w177_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w177_0 28 (by decide +kernel))
private def w177_1 : List Int := [-6,1,6,6,-1,-1,-1,-6,-6,-1,6,-1]
private theorem k177_1 : ClosedSkeleton12 w177_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w177_2 : List Int := [-1,-6,-6,-1,-6,-1,-1,-6,-6,-1,6,-1]
private theorem k177_2 : ClosedSkeleton12 w177_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w177_3 : List Int := [1,-6,-6,-1,6,-1,-1,-6,-6,-1,6,-1]
private theorem k177_3 : ClosedSkeleton12 w177_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w177_4 : List Int := [-6,-6,-1,-6,-1,-6,-1,-6,-6,-1,6,-1]
private theorem k177_4 : ClosedSkeleton12 w177_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w177_5 : List Int := [-6,-6,-1,6,-1,-6,-1,-6,-6,-1,6,-1]
private theorem k177_5 : ClosedSkeleton12 w177_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w177_6 : List Int := [6,-1,-6,1,1,-6,-1,-6,-6,-1,6,-1]
private theorem k177_6 : ClosedSkeleton12 w177_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w177_7 : List Int := [6,-1,6,1,1,-6,-1,-6,-6,-1,6,-1]
private theorem k177_7 : ClosedSkeleton12 w177_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w177_8 : List Int := [-1,-1,-1,6,1,-6,-1,-6,-6,-1,6,-1]
private theorem k177_8 : ClosedSkeleton12 w177_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w177_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w177_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w177_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w177_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w177_8 28 (by decide +kernel))
private def w177_9 : List Int := [1,1,1,6,1,-6,-1,-6,-6,-1,6,-1]
private theorem k177_9 : ClosedSkeleton12 w177_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w177_10 : List Int := [-1,-1,6,1,-6,-6,-1,-6,-6,-1,6,-1]
private theorem k177_10 : ClosedSkeleton12 w177_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w177_11 : List Int := [6,1,-6,-6,-6,-6,-1,-6,-6,-1,6,-1]
private theorem k177_11 : ClosedSkeleton12 w177_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket177 : List (List Int) := [w177_0,w177_1,w177_2,w177_3,w177_4,w177_5,w177_6,w177_7,w177_8,w177_9,w177_10,w177_11]
private theorem cov177 : dfaShardWords suffix177 6 = bucket177 := by decide +kernel
theorem close177 (v : List Int) (hv : v ∈ dfaShardWords suffix177 6) : ClosedSkeleton12 v := by
  rw [cov177] at hv
  simp only [bucket177,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k177_0
  · exact hv.symm ▸ k177_1
  · exact hv.symm ▸ k177_2
  · exact hv.symm ▸ k177_3
  · exact hv.symm ▸ k177_4
  · exact hv.symm ▸ k177_5
  · exact hv.symm ▸ k177_6
  · exact hv.symm ▸ k177_7
  · exact hv.symm ▸ k177_8
  · exact hv.symm ▸ k177_9
  · exact hv.symm ▸ k177_10
  · exact hv.symm ▸ k177_11
#print axioms close177
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix178 : List Int := [1,-6,-6,-1,6,-1]
private def w178_0 : List Int := [-1,-6,-1,-6,1,1,1,-6,-6,-1,6,-1]
private theorem k178_0 : ClosedSkeleton12 w178_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w178_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w178_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w178_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w178_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w178_0 28 (by decide +kernel))
private def w178_1 : List Int := [-6,1,6,6,1,1,1,-6,-6,-1,6,-1]
private theorem k178_1 : ClosedSkeleton12 w178_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w178_2 : List Int := [-6,-6,-1,-1,-6,1,1,-6,-6,-1,6,-1]
private theorem k178_2 : ClosedSkeleton12 w178_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w178_3 : List Int := [1,-6,-6,1,6,1,1,-6,-6,-1,6,-1]
private theorem k178_3 : ClosedSkeleton12 w178_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w178_4 : List Int := [6,-1,-1,6,6,1,1,-6,-6,-1,6,-1]
private theorem k178_4 : ClosedSkeleton12 w178_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w178_5 : List Int := [6,6,-1,-6,-1,-6,1,-6,-6,-1,6,-1]
private theorem k178_5 : ClosedSkeleton12 w178_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w178_6 : List Int := [-6,-1,-6,1,1,-6,1,-6,-6,-1,6,-1]
private theorem k178_6 : ClosedSkeleton12 w178_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w178_7 : List Int := [-1,-1,6,-1,-6,-6,1,-6,-6,-1,6,-1]
private theorem k178_7 : ClosedSkeleton12 w178_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w178_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w178_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w178_7 16 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (rejects_sound w178_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w178_7 28 (by decide +kernel))
private def w178_8 : List Int := [6,1,6,-1,-1,6,1,-6,-6,-1,6,-1]
private theorem k178_8 : ClosedSkeleton12 w178_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w178_9 : List Int := [-6,-6,1,6,1,6,1,-6,-6,-1,6,-1]
private theorem k178_9 : ClosedSkeleton12 w178_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w178_10 : List Int := [1,1,6,-1,6,6,1,-6,-6,-1,6,-1]
private theorem k178_10 : ClosedSkeleton12 w178_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w178_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w178_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w178_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w178_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w178_10 28 (by decide +kernel))
def bucket178 : List (List Int) := [w178_0,w178_1,w178_2,w178_3,w178_4,w178_5,w178_6,w178_7,w178_8,w178_9,w178_10]
private theorem cov178 : dfaShardWords suffix178 6 = bucket178 := by decide +kernel
theorem close178 (v : List Int) (hv : v ∈ dfaShardWords suffix178 6) : ClosedSkeleton12 v := by
  rw [cov178] at hv
  simp only [bucket178,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k178_0
  · exact hv.symm ▸ k178_1
  · exact hv.symm ▸ k178_2
  · exact hv.symm ▸ k178_3
  · exact hv.symm ▸ k178_4
  · exact hv.symm ▸ k178_5
  · exact hv.symm ▸ k178_6
  · exact hv.symm ▸ k178_7
  · exact hv.symm ▸ k178_8
  · exact hv.symm ▸ k178_9
  · exact hv.symm ▸ k178_10
#print axioms close178
end AK3.Cost13.Batch
