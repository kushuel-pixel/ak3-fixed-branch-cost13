import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix179 : List Int := [-6,-6,-6,-1,6,-1]
private def w179_0 : List Int := [-6,-6,-6,-6,-1,-1,-6,-6,-6,-1,6,-1]
private theorem k179_0 : ClosedSkeleton12 w179_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w179_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w179_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w179_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w179_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w179_0 28 (by decide +kernel))
private def w179_1 : List Int := [-1,-6,-6,-6,-6,-1,-6,-6,-6,-1,6,-1]
private theorem k179_1 : ClosedSkeleton12 w179_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w179_2 : List Int := [6,6,1,1,1,1,-6,-6,-6,-1,6,-1]
private theorem k179_2 : ClosedSkeleton12 w179_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w179_3 : List Int := [1,1,6,6,1,1,-6,-6,-6,-1,6,-1]
private theorem k179_3 : ClosedSkeleton12 w179_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w179_4 : List Int := [-6,-1,6,1,-6,1,-6,-6,-6,-1,6,-1]
private theorem k179_4 : ClosedSkeleton12 w179_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w179_5 : List Int := [6,-1,-6,1,6,1,-6,-6,-6,-1,6,-1]
private theorem k179_5 : ClosedSkeleton12 w179_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w179_6 : List Int := [6,-1,6,1,6,1,-6,-6,-6,-1,6,-1]
private theorem k179_6 : ClosedSkeleton12 w179_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w179_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w179_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w179_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w179_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w179_6 28 (by decide +kernel))
private def w179_7 : List Int := [-1,-1,-1,6,6,1,-6,-6,-6,-1,6,-1]
private theorem k179_7 : ClosedSkeleton12 w179_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w179_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w179_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w179_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w179_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w179_7 28 (by decide +kernel))
private def w179_8 : List Int := [1,1,1,6,6,1,-6,-6,-6,-1,6,-1]
private theorem k179_8 : ClosedSkeleton12 w179_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w179_9 : List Int := [-6,1,-6,-6,-1,-6,-6,-6,-6,-1,6,-1]
private theorem k179_9 : ClosedSkeleton12 w179_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w179_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w179_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w179_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w179_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w179_9 28 (by decide +kernel))
private def w179_10 : List Int := [-1,-6,-1,6,-1,-6,-6,-6,-6,-1,6,-1]
private theorem k179_10 : ClosedSkeleton12 w179_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w179_11 : List Int := [-6,1,-6,-6,1,-6,-6,-6,-6,-1,6,-1]
private theorem k179_11 : ClosedSkeleton12 w179_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w179_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w179_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w179_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w179_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w179_11 28 (by decide +kernel))
private def w179_12 : List Int := [-1,-6,-1,6,1,-6,-6,-6,-6,-1,6,-1]
private theorem k179_12 : ClosedSkeleton12 w179_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w179_13 : List Int := [-6,-1,-1,-6,-6,-6,-6,-6,-6,-1,6,-1]
private theorem k179_13 : ClosedSkeleton12 w179_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket179 : List (List Int) := [w179_0,w179_1,w179_2,w179_3,w179_4,w179_5,w179_6,w179_7,w179_8,w179_9,w179_10,w179_11,w179_12,w179_13]
private theorem cov179 : dfaShardWords suffix179 6 = bucket179 := by decide +kernel
theorem close179 (v : List Int) (hv : v ∈ dfaShardWords suffix179 6) : ClosedSkeleton12 v := by
  rw [cov179] at hv
  simp only [bucket179,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k179_0
  · exact hv.symm ▸ k179_1
  · exact hv.symm ▸ k179_2
  · exact hv.symm ▸ k179_3
  · exact hv.symm ▸ k179_4
  · exact hv.symm ▸ k179_5
  · exact hv.symm ▸ k179_6
  · exact hv.symm ▸ k179_7
  · exact hv.symm ▸ k179_8
  · exact hv.symm ▸ k179_9
  · exact hv.symm ▸ k179_10
  · exact hv.symm ▸ k179_11
  · exact hv.symm ▸ k179_12
  · exact hv.symm ▸ k179_13
#print axioms close179
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix180 : List Int := [-1,-1,6,-1,6,-1]
private def w180_0 : List Int := [6,-1,-1,-6,-1,-1,-1,-1,6,-1,6,-1]
private theorem k180_0 : ClosedSkeleton12 w180_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w180_1 : List Int := [-1,-6,1,1,-6,-1,-1,-1,6,-1,6,-1]
private theorem k180_1 : ClosedSkeleton12 w180_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w180_2 : List Int := [-6,1,6,-1,6,-1,-1,-1,6,-1,6,-1]
private theorem k180_2 : ClosedSkeleton12 w180_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w180_3 : List Int := [-6,1,6,1,6,-1,-1,-1,6,-1,6,-1]
private theorem k180_3 : ClosedSkeleton12 w180_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w180_4 : List Int := [6,6,1,6,6,-1,-1,-1,6,-1,6,-1]
private theorem k180_4 : ClosedSkeleton12 w180_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w180_5 : List Int := [-6,-1,6,6,-1,-6,-1,-1,6,-1,6,-1]
private theorem k180_5 : ClosedSkeleton12 w180_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w180_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w180_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w180_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w180_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w180_5 28 (by decide +kernel))
private def w180_6 : List Int := [1,1,6,1,1,-6,-1,-1,6,-1,6,-1]
private theorem k180_6 : ClosedSkeleton12 w180_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w180_7 : List Int := [-1,6,1,-6,1,-6,-1,-1,6,-1,6,-1]
private theorem k180_7 : ClosedSkeleton12 w180_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w180_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w180_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w180_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w180_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w180_7 28 (by decide +kernel))
private def w180_8 : List Int := [-1,6,1,6,1,-6,-1,-1,6,-1,6,-1]
private theorem k180_8 : ClosedSkeleton12 w180_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w180_9 : List Int := [1,-6,-6,-1,-6,-6,-1,-1,6,-1,6,-1]
private theorem k180_9 : ClosedSkeleton12 w180_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w180_10 : List Int := [1,-6,-1,-6,-1,6,-1,-1,6,-1,6,-1]
private theorem k180_10 : ClosedSkeleton12 w180_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w180_11 : List Int := [1,-6,1,-6,-1,6,-1,-1,6,-1,6,-1]
private theorem k180_11 : ClosedSkeleton12 w180_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w180_12 : List Int := [-1,-1,6,1,1,6,-1,-1,6,-1,6,-1]
private theorem k180_12 : ClosedSkeleton12 w180_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w180_13 : List Int := [6,1,-6,-6,1,6,-1,-1,6,-1,6,-1]
private theorem k180_13 : ClosedSkeleton12 w180_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w180_14 : List Int := [-1,-6,-6,-1,6,6,-1,-1,6,-1,6,-1]
private theorem k180_14 : ClosedSkeleton12 w180_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket180 : List (List Int) := [w180_0,w180_1,w180_2,w180_3,w180_4,w180_5,w180_6,w180_7,w180_8,w180_9,w180_10,w180_11,w180_12,w180_13,w180_14]
private theorem cov180 : dfaShardWords suffix180 6 = bucket180 := by decide +kernel
theorem close180 (v : List Int) (hv : v ∈ dfaShardWords suffix180 6) : ClosedSkeleton12 v := by
  rw [cov180] at hv
  simp only [bucket180,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k180_0
  · exact hv.symm ▸ k180_1
  · exact hv.symm ▸ k180_2
  · exact hv.symm ▸ k180_3
  · exact hv.symm ▸ k180_4
  · exact hv.symm ▸ k180_5
  · exact hv.symm ▸ k180_6
  · exact hv.symm ▸ k180_7
  · exact hv.symm ▸ k180_8
  · exact hv.symm ▸ k180_9
  · exact hv.symm ▸ k180_10
  · exact hv.symm ▸ k180_11
  · exact hv.symm ▸ k180_12
  · exact hv.symm ▸ k180_13
  · exact hv.symm ▸ k180_14
#print axioms close180
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix181 : List Int := [-6,-1,6,-1,6,-1]
private def w181_0 : List Int := [-1,-1,-1,6,-1,-1,-6,-1,6,-1,6,-1]
private theorem k181_0 : ClosedSkeleton12 w181_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w181_1 : List Int := [1,1,1,6,-1,-1,-6,-1,6,-1,6,-1]
private theorem k181_1 : ClosedSkeleton12 w181_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w181_2 : List Int := [6,-1,-6,-6,-6,-1,-6,-1,6,-1,6,-1]
private theorem k181_2 : ClosedSkeleton12 w181_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w181_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w181_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w181_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w181_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w181_2 28 (by decide +kernel))
private def w181_3 : List Int := [6,-1,6,6,6,-1,-6,-1,6,-1,6,-1]
private theorem k181_3 : ClosedSkeleton12 w181_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w181_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w181_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w181_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w181_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w181_3 28 (by decide +kernel))
private def w181_4 : List Int := [-6,-6,-1,-6,1,1,-6,-1,6,-1,6,-1]
private theorem k181_4 : ClosedSkeleton12 w181_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w181_4 4 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w181_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w181_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w181_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w181_4 28 (by decide +kernel))
private def w181_5 : List Int := [-6,-6,-1,6,1,1,-6,-1,6,-1,6,-1]
private theorem k181_5 : ClosedSkeleton12 w181_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w181_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w181_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w181_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w181_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w181_5 28 (by decide +kernel))
private def w181_6 : List Int := [-6,-1,-1,-1,-6,1,-6,-1,6,-1,6,-1]
private theorem k181_6 : ClosedSkeleton12 w181_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w181_7 : List Int := [-6,1,1,1,-6,1,-6,-1,6,-1,6,-1]
private theorem k181_7 : ClosedSkeleton12 w181_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w181_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w181_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w181_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w181_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w181_7 28 (by decide +kernel))
private def w181_8 : List Int := [1,1,-6,1,-6,1,-6,-1,6,-1,6,-1]
private theorem k181_8 : ClosedSkeleton12 w181_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w181_9 : List Int := [-1,-6,1,6,6,1,-6,-1,6,-1,6,-1]
private theorem k181_9 : ClosedSkeleton12 w181_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w181_10 : List Int := [1,-6,-6,-1,-1,-6,-6,-1,6,-1,6,-1]
private theorem k181_10 : ClosedSkeleton12 w181_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w181_11 : List Int := [-1,-1,-6,-6,1,-6,-6,-1,6,-1,6,-1]
private theorem k181_11 : ClosedSkeleton12 w181_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w181_12 : List Int := [-6,1,-6,1,-6,-6,-6,-1,6,-1,6,-1]
private theorem k181_12 : ClosedSkeleton12 w181_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w181_13 : List Int := [-6,-6,1,-6,-6,-6,-6,-1,6,-1,6,-1]
private theorem k181_13 : ClosedSkeleton12 w181_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket181 : List (List Int) := [w181_0,w181_1,w181_2,w181_3,w181_4,w181_5,w181_6,w181_7,w181_8,w181_9,w181_10,w181_11,w181_12,w181_13]
private theorem cov181 : dfaShardWords suffix181 6 = bucket181 := by decide +kernel
theorem close181 (v : List Int) (hv : v ∈ dfaShardWords suffix181 6) : ClosedSkeleton12 v := by
  rw [cov181] at hv
  simp only [bucket181,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k181_0
  · exact hv.symm ▸ k181_1
  · exact hv.symm ▸ k181_2
  · exact hv.symm ▸ k181_3
  · exact hv.symm ▸ k181_4
  · exact hv.symm ▸ k181_5
  · exact hv.symm ▸ k181_6
  · exact hv.symm ▸ k181_7
  · exact hv.symm ▸ k181_8
  · exact hv.symm ▸ k181_9
  · exact hv.symm ▸ k181_10
  · exact hv.symm ▸ k181_11
  · exact hv.symm ▸ k181_12
  · exact hv.symm ▸ k181_13
#print axioms close181
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix182 : List Int := [6,-1,6,-1,6,-1]
private def w182_0 : List Int := [6,1,6,-1,-1,-1,6,-1,6,-1,6,-1]
private theorem k182_0 : ClosedSkeleton12 w182_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w182_1 : List Int := [-1,6,-1,-6,-6,-1,6,-1,6,-1,6,-1]
private theorem k182_1 : ClosedSkeleton12 w182_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w182_2 : List Int := [1,1,6,-1,6,-1,6,-1,6,-1,6,-1]
private theorem k182_2 : ClosedSkeleton12 w182_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w182_3 : List Int := [1,6,1,1,1,1,6,-1,6,-1,6,-1]
private theorem k182_3 : ClosedSkeleton12 w182_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w182_4 : List Int := [6,1,6,1,1,1,6,-1,6,-1,6,-1]
private theorem k182_4 : ClosedSkeleton12 w182_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w182_5 : List Int := [-1,-1,-6,-1,-6,1,6,-1,6,-1,6,-1]
private theorem k182_5 : ClosedSkeleton12 w182_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w182_6 : List Int := [-1,-1,-6,1,-6,1,6,-1,6,-1,6,-1]
private theorem k182_6 : ClosedSkeleton12 w182_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w182_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w182_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w182_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w182_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w182_6 28 (by decide +kernel))
private def w182_7 : List Int := [-6,-6,-6,1,6,1,6,-1,6,-1,6,-1]
private theorem k182_7 : ClosedSkeleton12 w182_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w182_8 : List Int := [6,6,6,1,6,1,6,-1,6,-1,6,-1]
private theorem k182_8 : ClosedSkeleton12 w182_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w182_9 : List Int := [1,-6,-1,6,6,1,6,-1,6,-1,6,-1]
private theorem k182_9 : ClosedSkeleton12 w182_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w182_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w182_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w182_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w182_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w182_9 28 (by decide +kernel))
private def w182_10 : List Int := [1,-6,1,6,6,1,6,-1,6,-1,6,-1]
private theorem k182_10 : ClosedSkeleton12 w182_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w182_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w182_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w182_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w182_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w182_10 28 (by decide +kernel))
private def w182_11 : List Int := [6,1,1,-6,-1,6,6,-1,6,-1,6,-1]
private theorem k182_11 : ClosedSkeleton12 w182_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w182_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w182_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w182_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w182_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w182_11 28 (by decide +kernel))
private def w182_12 : List Int := [6,1,1,6,-1,6,6,-1,6,-1,6,-1]
private theorem k182_12 : ClosedSkeleton12 w182_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w182_13 : List Int := [6,6,6,6,1,6,6,-1,6,-1,6,-1]
private theorem k182_13 : ClosedSkeleton12 w182_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w182_14 : List Int := [-6,1,-6,1,6,6,6,-1,6,-1,6,-1]
private theorem k182_14 : ClosedSkeleton12 w182_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket182 : List (List Int) := [w182_0,w182_1,w182_2,w182_3,w182_4,w182_5,w182_6,w182_7,w182_8,w182_9,w182_10,w182_11,w182_12,w182_13,w182_14]
private theorem cov182 : dfaShardWords suffix182 6 = bucket182 := by decide +kernel
theorem close182 (v : List Int) (hv : v ∈ dfaShardWords suffix182 6) : ClosedSkeleton12 v := by
  rw [cov182] at hv
  simp only [bucket182,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k182_0
  · exact hv.symm ▸ k182_1
  · exact hv.symm ▸ k182_2
  · exact hv.symm ▸ k182_3
  · exact hv.symm ▸ k182_4
  · exact hv.symm ▸ k182_5
  · exact hv.symm ▸ k182_6
  · exact hv.symm ▸ k182_7
  · exact hv.symm ▸ k182_8
  · exact hv.symm ▸ k182_9
  · exact hv.symm ▸ k182_10
  · exact hv.symm ▸ k182_11
  · exact hv.symm ▸ k182_12
  · exact hv.symm ▸ k182_13
  · exact hv.symm ▸ k182_14
#print axioms close182
end AK3.Cost13.Batch
