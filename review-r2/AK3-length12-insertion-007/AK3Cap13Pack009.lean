import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix39 : List Int := [-1,-6,1,-6,-1,-1]
private def w39_0 : List Int := [-1,6,-1,-6,-1,-1,-1,-6,1,-6,-1,-1]
private theorem k39_0 : ClosedSkeleton12 w39_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w39_1 : List Int := [1,6,-1,6,-1,-1,-1,-6,1,-6,-1,-1]
private theorem k39_1 : ClosedSkeleton12 w39_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w39_2 : List Int := [-6,-6,-1,-1,-6,-1,-1,-6,1,-6,-1,-1]
private theorem k39_2 : ClosedSkeleton12 w39_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w39_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w39_2 10 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w39_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w39_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w39_2 28 (by decide +kernel))
private def w39_3 : List Int := [1,-6,-6,1,6,-1,-1,-6,1,-6,-1,-1]
private theorem k39_3 : ClosedSkeleton12 w39_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w39_3 4 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w39_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w39_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w39_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w39_3 28 (by decide +kernel))
private def w39_4 : List Int := [6,-1,-1,6,6,-1,-1,-6,1,-6,-1,-1]
private theorem k39_4 : ClosedSkeleton12 w39_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w39_5 : List Int := [-1,-1,-1,-6,1,-6,-1,-6,1,-6,-1,-1]
private theorem k39_5 : ClosedSkeleton12 w39_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w39_6 : List Int := [1,1,1,-6,1,-6,-1,-6,1,-6,-1,-1]
private theorem k39_6 : ClosedSkeleton12 w39_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w39_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w39_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w39_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w39_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w39_6 28 (by decide +kernel))
private def w39_7 : List Int := [-6,1,-6,-6,-6,-6,-1,-6,1,-6,-1,-1]
private theorem k39_7 : ClosedSkeleton12 w39_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w39_8 : List Int := [-6,1,6,-1,-1,6,-1,-6,1,-6,-1,-1]
private theorem k39_8 : ClosedSkeleton12 w39_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w39_9 : List Int := [6,6,1,6,-1,6,-1,-6,1,-6,-1,-1]
private theorem k39_9 : ClosedSkeleton12 w39_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w39_10 : List Int := [-6,1,6,1,1,6,-1,-6,1,-6,-1,-1]
private theorem k39_10 : ClosedSkeleton12 w39_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w39_11 : List Int := [6,6,1,6,1,6,-1,-6,1,-6,-1,-1]
private theorem k39_11 : ClosedSkeleton12 w39_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w39_12 : List Int := [1,1,-6,-1,6,6,-1,-6,1,-6,-1,-1]
private theorem k39_12 : ClosedSkeleton12 w39_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket39 : List (List Int) := [w39_0,w39_1,w39_2,w39_3,w39_4,w39_5,w39_6,w39_7,w39_8,w39_9,w39_10,w39_11,w39_12]
private theorem cov39 : dfaShardWords suffix39 6 = bucket39 := by decide +kernel
theorem close39 (v : List Int) (hv : v ∈ dfaShardWords suffix39 6) : ClosedSkeleton12 v := by
  rw [cov39] at hv
  simp only [bucket39,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k39_0
  · exact hv.symm ▸ k39_1
  · exact hv.symm ▸ k39_2
  · exact hv.symm ▸ k39_3
  · exact hv.symm ▸ k39_4
  · exact hv.symm ▸ k39_5
  · exact hv.symm ▸ k39_6
  · exact hv.symm ▸ k39_7
  · exact hv.symm ▸ k39_8
  · exact hv.symm ▸ k39_9
  · exact hv.symm ▸ k39_10
  · exact hv.symm ▸ k39_11
  · exact hv.symm ▸ k39_12
#print axioms close39
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix40 : List Int := [1,-6,1,-6,-1,-1]
private def w40_0 : List Int := [-1,6,-1,-6,1,1,1,-6,1,-6,-1,-1]
private theorem k40_0 : ClosedSkeleton12 w40_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w40_1 : List Int := [1,6,-1,6,1,1,1,-6,1,-6,-1,-1]
private theorem k40_1 : ClosedSkeleton12 w40_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w40_2 : List Int := [6,6,-1,-1,-6,1,1,-6,1,-6,-1,-1]
private theorem k40_2 : ClosedSkeleton12 w40_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w40_3 : List Int := [-1,6,6,-1,-6,1,1,-6,1,-6,-1,-1]
private theorem k40_3 : ClosedSkeleton12 w40_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w40_4 : List Int := [-6,-1,-1,6,6,1,1,-6,1,-6,-1,-1]
private theorem k40_4 : ClosedSkeleton12 w40_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w40_5 : List Int := [-6,-6,-1,-6,-1,-6,1,-6,1,-6,-1,-1]
private theorem k40_5 : ClosedSkeleton12 w40_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w40_6 : List Int := [-6,-6,-1,6,-1,-6,1,-6,1,-6,-1,-1]
private theorem k40_6 : ClosedSkeleton12 w40_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w40_7 : List Int := [6,-1,-6,1,1,-6,1,-6,1,-6,-1,-1]
private theorem k40_7 : ClosedSkeleton12 w40_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w40_8 : List Int := [6,-1,6,1,1,-6,1,-6,1,-6,-1,-1]
private theorem k40_8 : ClosedSkeleton12 w40_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w40_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w40_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w40_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w40_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w40_8 28 (by decide +kernel))
private def w40_9 : List Int := [-1,-1,-1,6,1,-6,1,-6,1,-6,-1,-1]
private theorem k40_9 : ClosedSkeleton12 w40_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w40_10 : List Int := [1,1,1,6,1,-6,1,-6,1,-6,-1,-1]
private theorem k40_10 : ClosedSkeleton12 w40_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w40_11 : List Int := [-1,-1,6,1,-6,-6,1,-6,1,-6,-1,-1]
private theorem k40_11 : ClosedSkeleton12 w40_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w40_12 : List Int := [6,1,-6,-6,-6,-6,1,-6,1,-6,-1,-1]
private theorem k40_12 : ClosedSkeleton12 w40_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket40 : List (List Int) := [w40_0,w40_1,w40_2,w40_3,w40_4,w40_5,w40_6,w40_7,w40_8,w40_9,w40_10,w40_11,w40_12]
private theorem cov40 : dfaShardWords suffix40 6 = bucket40 := by decide +kernel
theorem close40 (v : List Int) (hv : v ∈ dfaShardWords suffix40 6) : ClosedSkeleton12 v := by
  rw [cov40] at hv
  simp only [bucket40,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k40_0
  · exact hv.symm ▸ k40_1
  · exact hv.symm ▸ k40_2
  · exact hv.symm ▸ k40_3
  · exact hv.symm ▸ k40_4
  · exact hv.symm ▸ k40_5
  · exact hv.symm ▸ k40_6
  · exact hv.symm ▸ k40_7
  · exact hv.symm ▸ k40_8
  · exact hv.symm ▸ k40_9
  · exact hv.symm ▸ k40_10
  · exact hv.symm ▸ k40_11
  · exact hv.symm ▸ k40_12
#print axioms close40
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix41 : List Int := [-6,-6,1,-6,-1,-1]
private def w41_0 : List Int := [6,6,-1,6,6,-1,-6,-6,1,-6,-1,-1]
private theorem k41_0 : ClosedSkeleton12 w41_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w41_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w41_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w41_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w41_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w41_0 28 (by decide +kernel))
private def w41_1 : List Int := [-1,6,6,6,6,-1,-6,-6,1,-6,-1,-1]
private theorem k41_1 : ClosedSkeleton12 w41_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w41_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w41_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w41_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w41_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w41_1 28 (by decide +kernel))
private def w41_2 : List Int := [-6,1,1,-6,1,1,-6,-6,1,-6,-1,-1]
private theorem k41_2 : ClosedSkeleton12 w41_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w41_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w41_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w41_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w41_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w41_2 28 (by decide +kernel))
private def w41_3 : List Int := [1,1,-6,-6,1,1,-6,-6,1,-6,-1,-1]
private theorem k41_3 : ClosedSkeleton12 w41_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w41_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w41_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w41_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w41_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w41_3 28 (by decide +kernel))
private def w41_4 : List Int := [-1,6,-1,-1,-6,1,-6,-6,1,-6,-1,-1]
private theorem k41_4 : ClosedSkeleton12 w41_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w41_5 : List Int := [-6,-1,-6,1,-6,1,-6,-6,1,-6,-1,-1]
private theorem k41_5 : ClosedSkeleton12 w41_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w41_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w41_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w41_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w41_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w41_5 28 (by decide +kernel))
private def w41_6 : List Int := [-1,6,-1,-1,6,1,-6,-6,1,-6,-1,-1]
private theorem k41_6 : ClosedSkeleton12 w41_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w41_7 : List Int := [-6,-1,-6,1,6,1,-6,-6,1,-6,-1,-1]
private theorem k41_7 : ClosedSkeleton12 w41_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w41_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w41_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w41_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w41_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w41_7 28 (by decide +kernel))
private def w41_8 : List Int := [1,-6,-1,-6,-1,-6,-6,-6,1,-6,-1,-1]
private theorem k41_8 : ClosedSkeleton12 w41_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w41_9 : List Int := [1,-6,1,-6,-1,-6,-6,-6,1,-6,-1,-1]
private theorem k41_9 : ClosedSkeleton12 w41_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w41_10 : List Int := [-1,-1,6,1,1,-6,-6,-6,1,-6,-1,-1]
private theorem k41_10 : ClosedSkeleton12 w41_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w41_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w41_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w41_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w41_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w41_10 28 (by decide +kernel))
private def w41_11 : List Int := [6,1,-6,-6,1,-6,-6,-6,1,-6,-1,-1]
private theorem k41_11 : ClosedSkeleton12 w41_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket41 : List (List Int) := [w41_0,w41_1,w41_2,w41_3,w41_4,w41_5,w41_6,w41_7,w41_8,w41_9,w41_10,w41_11]
private theorem cov41 : dfaShardWords suffix41 6 = bucket41 := by decide +kernel
theorem close41 (v : List Int) (hv : v ∈ dfaShardWords suffix41 6) : ClosedSkeleton12 v := by
  rw [cov41] at hv
  simp only [bucket41,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k41_0
  · exact hv.symm ▸ k41_1
  · exact hv.symm ▸ k41_2
  · exact hv.symm ▸ k41_3
  · exact hv.symm ▸ k41_4
  · exact hv.symm ▸ k41_5
  · exact hv.symm ▸ k41_6
  · exact hv.symm ▸ k41_7
  · exact hv.symm ▸ k41_8
  · exact hv.symm ▸ k41_9
  · exact hv.symm ▸ k41_10
  · exact hv.symm ▸ k41_11
#print axioms close41
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix42 : List Int := [-1,6,1,-6,-1,-1]
private def w42_0 : List Int := [1,1,6,-1,-1,-1,-1,6,1,-6,-1,-1]
private theorem k42_0 : ClosedSkeleton12 w42_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w42_1 : List Int := [1,6,-1,-6,-1,-1,-1,6,1,-6,-1,-1]
private theorem k42_1 : ClosedSkeleton12 w42_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w42_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w42_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w42_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w42_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w42_1 28 (by decide +kernel))
private def w42_2 : List Int := [-1,-6,-6,1,-6,-1,-1,6,1,-6,-1,-1]
private theorem k42_2 : ClosedSkeleton12 w42_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w42_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w42_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w42_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w42_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w42_2 28 (by decide +kernel))
private def w42_3 : List Int := [-1,-6,-6,1,6,-1,-1,6,1,-6,-1,-1]
private theorem k42_3 : ClosedSkeleton12 w42_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w42_4 : List Int := [-1,-6,-1,-1,-1,-6,-1,6,1,-6,-1,-1]
private theorem k42_4 : ClosedSkeleton12 w42_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w42_5 : List Int := [-1,-1,-1,-6,-1,-6,-1,6,1,-6,-1,-1]
private theorem k42_5 : ClosedSkeleton12 w42_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w42_6 : List Int := [1,1,1,-6,-1,-6,-1,6,1,-6,-1,-1]
private theorem k42_6 : ClosedSkeleton12 w42_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w42_7 : List Int := [-1,-6,1,1,1,-6,-1,6,1,-6,-1,-1]
private theorem k42_7 : ClosedSkeleton12 w42_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w42_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w42_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w42_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w42_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w42_7 28 (by decide +kernel))
private def w42_8 : List Int := [-6,-6,-6,-1,-6,-6,-1,6,1,-6,-1,-1]
private theorem k42_8 : ClosedSkeleton12 w42_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w42_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w42_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w42_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w42_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w42_8 28 (by decide +kernel))
private def w42_9 : List Int := [6,6,6,-1,-6,-6,-1,6,1,-6,-1,-1]
private theorem k42_9 : ClosedSkeleton12 w42_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w42_10 : List Int := [-6,-1,-6,-6,-6,-6,-1,6,1,-6,-1,-1]
private theorem k42_10 : ClosedSkeleton12 w42_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w42_11 : List Int := [1,-6,-6,-6,1,6,-1,6,1,-6,-1,-1]
private theorem k42_11 : ClosedSkeleton12 w42_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w42_12 : List Int := [1,6,6,6,1,6,-1,6,1,-6,-1,-1]
private theorem k42_12 : ClosedSkeleton12 w42_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w42_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w42_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w42_12 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w42_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w42_12 28 (by decide +kernel))
def bucket42 : List (List Int) := [w42_0,w42_1,w42_2,w42_3,w42_4,w42_5,w42_6,w42_7,w42_8,w42_9,w42_10,w42_11,w42_12]
private theorem cov42 : dfaShardWords suffix42 6 = bucket42 := by decide +kernel
theorem close42 (v : List Int) (hv : v ∈ dfaShardWords suffix42 6) : ClosedSkeleton12 v := by
  rw [cov42] at hv
  simp only [bucket42,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k42_0
  · exact hv.symm ▸ k42_1
  · exact hv.symm ▸ k42_2
  · exact hv.symm ▸ k42_3
  · exact hv.symm ▸ k42_4
  · exact hv.symm ▸ k42_5
  · exact hv.symm ▸ k42_6
  · exact hv.symm ▸ k42_7
  · exact hv.symm ▸ k42_8
  · exact hv.symm ▸ k42_9
  · exact hv.symm ▸ k42_10
  · exact hv.symm ▸ k42_11
  · exact hv.symm ▸ k42_12
#print axioms close42
end AK3.Cost13.Batch
