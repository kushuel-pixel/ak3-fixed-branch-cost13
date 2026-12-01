import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix463 : List Int := [1,-6,-1,6,6,1]
private def w463_0 : List Int := [6,-1,-1,-6,1,1,1,-6,-1,6,6,1]
private theorem k463_0 : ClosedSkeleton12 w463_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w463_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w463_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w463_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w463_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w463_0 28 (by decide +kernel))
private def w463_1 : List Int := [-6,-1,-6,-1,-6,1,1,-6,-1,6,6,1]
private theorem k463_1 : ClosedSkeleton12 w463_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w463_2 : List Int := [-1,6,1,1,-6,1,1,-6,-1,6,6,1]
private theorem k463_2 : ClosedSkeleton12 w463_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w463_3 : List Int := [1,6,1,1,6,1,1,-6,-1,6,6,1]
private theorem k463_3 : ClosedSkeleton12 w463_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w463_4 : List Int := [6,1,6,1,6,1,1,-6,-1,6,6,1]
private theorem k463_4 : ClosedSkeleton12 w463_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w463_5 : List Int := [-6,1,1,1,1,-6,1,-6,-1,6,6,1]
private theorem k463_5 : ClosedSkeleton12 w463_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w463_6 : List Int := [1,1,-6,1,1,-6,1,-6,-1,6,6,1]
private theorem k463_6 : ClosedSkeleton12 w463_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w463_7 : List Int := [-6,1,-6,-6,-1,6,1,-6,-1,6,6,1]
private theorem k463_7 : ClosedSkeleton12 w463_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w463_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w463_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w463_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w463_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w463_7 28 (by decide +kernel))
private def w463_8 : List Int := [-1,-6,-1,6,-1,6,1,-6,-1,6,6,1]
private theorem k463_8 : ClosedSkeleton12 w463_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w463_9 : List Int := [-6,1,-6,-6,1,6,1,-6,-1,6,6,1]
private theorem k463_9 : ClosedSkeleton12 w463_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w463_10 : List Int := [-1,-6,-1,6,1,6,1,-6,-1,6,6,1]
private theorem k463_10 : ClosedSkeleton12 w463_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w463_11 : List Int := [6,6,-1,-1,6,6,1,-6,-1,6,6,1]
private theorem k463_11 : ClosedSkeleton12 w463_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w463_12 : List Int := [-1,6,6,-1,6,6,1,-6,-1,6,6,1]
private theorem k463_12 : ClosedSkeleton12 w463_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket463 : List (List Int) := [w463_0,w463_1,w463_2,w463_3,w463_4,w463_5,w463_6,w463_7,w463_8,w463_9,w463_10,w463_11,w463_12]
private theorem cov463 : dfaShardWords suffix463 6 = bucket463 := by decide +kernel
theorem close463 (v : List Int) (hv : v ∈ dfaShardWords suffix463 6) : ClosedSkeleton12 v := by
  rw [cov463] at hv
  simp only [bucket463,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k463_0
  · exact hv.symm ▸ k463_1
  · exact hv.symm ▸ k463_2
  · exact hv.symm ▸ k463_3
  · exact hv.symm ▸ k463_4
  · exact hv.symm ▸ k463_5
  · exact hv.symm ▸ k463_6
  · exact hv.symm ▸ k463_7
  · exact hv.symm ▸ k463_8
  · exact hv.symm ▸ k463_9
  · exact hv.symm ▸ k463_10
  · exact hv.symm ▸ k463_11
  · exact hv.symm ▸ k463_12
#print axioms close463
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix464 : List Int := [-6,-6,-1,6,6,1]
private def w464_0 : List Int := [-1,-1,-1,6,-1,-1,-6,-6,-1,6,6,1]
private theorem k464_0 : ClosedSkeleton12 w464_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w464_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w464_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w464_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w464_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w464_0 28 (by decide +kernel))
private def w464_1 : List Int := [1,1,1,6,-1,-1,-6,-6,-1,6,6,1]
private theorem k464_1 : ClosedSkeleton12 w464_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w464_2 : List Int := [6,-1,-6,-6,-6,-1,-6,-6,-1,6,6,1]
private theorem k464_2 : ClosedSkeleton12 w464_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w464_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w464_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w464_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w464_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w464_2 28 (by decide +kernel))
private def w464_3 : List Int := [6,-1,6,6,6,-1,-6,-6,-1,6,6,1]
private theorem k464_3 : ClosedSkeleton12 w464_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w464_4 : List Int := [-6,-6,-1,-6,1,1,-6,-6,-1,6,6,1]
private theorem k464_4 : ClosedSkeleton12 w464_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w464_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w464_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w464_4 16 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (rejects_sound w464_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w464_4 28 (by decide +kernel))
private def w464_5 : List Int := [-6,-6,-1,6,1,1,-6,-6,-1,6,6,1]
private theorem k464_5 : ClosedSkeleton12 w464_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w464_6 : List Int := [-6,-1,-1,-1,-6,1,-6,-6,-1,6,6,1]
private theorem k464_6 : ClosedSkeleton12 w464_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w464_7 : List Int := [-6,1,1,1,-6,1,-6,-6,-1,6,6,1]
private theorem k464_7 : ClosedSkeleton12 w464_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w464_8 : List Int := [1,1,-6,1,-6,1,-6,-6,-1,6,6,1]
private theorem k464_8 : ClosedSkeleton12 w464_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w464_9 : List Int := [-1,-6,1,6,6,1,-6,-6,-1,6,6,1]
private theorem k464_9 : ClosedSkeleton12 w464_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w464_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w464_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w464_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w464_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w464_9 28 (by decide +kernel))
private def w464_10 : List Int := [1,-6,-6,-1,-1,-6,-6,-6,-1,6,6,1]
private theorem k464_10 : ClosedSkeleton12 w464_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w464_11 : List Int := [-1,-1,-6,-6,1,-6,-6,-6,-1,6,6,1]
private theorem k464_11 : ClosedSkeleton12 w464_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w464_12 : List Int := [-6,1,-6,1,-6,-6,-6,-6,-1,6,6,1]
private theorem k464_12 : ClosedSkeleton12 w464_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w464_13 : List Int := [-6,-6,1,-6,-6,-6,-6,-6,-1,6,6,1]
private theorem k464_13 : ClosedSkeleton12 w464_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket464 : List (List Int) := [w464_0,w464_1,w464_2,w464_3,w464_4,w464_5,w464_6,w464_7,w464_8,w464_9,w464_10,w464_11,w464_12,w464_13]
private theorem cov464 : dfaShardWords suffix464 6 = bucket464 := by decide +kernel
theorem close464 (v : List Int) (hv : v ∈ dfaShardWords suffix464 6) : ClosedSkeleton12 v := by
  rw [cov464] at hv
  simp only [bucket464,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k464_0
  · exact hv.symm ▸ k464_1
  · exact hv.symm ▸ k464_2
  · exact hv.symm ▸ k464_3
  · exact hv.symm ▸ k464_4
  · exact hv.symm ▸ k464_5
  · exact hv.symm ▸ k464_6
  · exact hv.symm ▸ k464_7
  · exact hv.symm ▸ k464_8
  · exact hv.symm ▸ k464_9
  · exact hv.symm ▸ k464_10
  · exact hv.symm ▸ k464_11
  · exact hv.symm ▸ k464_12
  · exact hv.symm ▸ k464_13
#print axioms close464
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix465 : List Int := [-1,6,-1,6,6,1]
private def w465_0 : List Int := [-6,-6,-1,-1,-1,-1,-1,6,-1,6,6,1]
private theorem k465_0 : ClosedSkeleton12 w465_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w465_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w465_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w465_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w465_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w465_0 28 (by decide +kernel))
private def w465_1 : List Int := [-1,-6,-1,-1,-6,-1,-1,6,-1,6,6,1]
private theorem k465_1 : ClosedSkeleton12 w465_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w465_2 : List Int := [-1,-1,-1,-6,-6,-1,-1,6,-1,6,6,1]
private theorem k465_2 : ClosedSkeleton12 w465_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w465_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w465_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w465_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w465_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w465_2 28 (by decide +kernel))
private def w465_3 : List Int := [1,1,1,-6,-6,-1,-1,6,-1,6,6,1]
private theorem k465_3 : ClosedSkeleton12 w465_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w465_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w465_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w465_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w465_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w465_3 28 (by decide +kernel))
private def w465_4 : List Int := [-6,-1,6,1,6,-1,-1,6,-1,6,6,1]
private theorem k465_4 : ClosedSkeleton12 w465_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w465_5 : List Int := [6,-1,-1,-1,-1,-6,-1,6,-1,6,6,1]
private theorem k465_5 : ClosedSkeleton12 w465_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w465_6 : List Int := [-1,-6,1,-6,-1,-6,-1,6,-1,6,6,1]
private theorem k465_6 : ClosedSkeleton12 w465_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w465_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w465_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w465_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w465_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w465_6 28 (by decide +kernel))
private def w465_7 : List Int := [1,6,1,-6,1,-6,-1,6,-1,6,6,1]
private theorem k465_7 : ClosedSkeleton12 w465_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w465_8 : List Int := [-6,-6,1,1,-6,-6,-1,6,-1,6,6,1]
private theorem k465_8 : ClosedSkeleton12 w465_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w465_9 : List Int := [6,1,1,-6,-6,-6,-1,6,-1,6,6,1]
private theorem k465_9 : ClosedSkeleton12 w465_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w465_10 : List Int := [6,-1,-1,-1,-1,6,-1,6,-1,6,6,1]
private theorem k465_10 : ClosedSkeleton12 w465_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w465_11 : List Int := [-1,-6,1,-6,-1,6,-1,6,-1,6,6,1]
private theorem k465_11 : ClosedSkeleton12 w465_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w465_12 : List Int := [1,6,1,-6,1,6,-1,6,-1,6,6,1]
private theorem k465_12 : ClosedSkeleton12 w465_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w465_13 : List Int := [-6,-6,1,1,6,6,-1,6,-1,6,6,1]
private theorem k465_13 : ClosedSkeleton12 w465_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w465_14 : List Int := [6,1,1,6,6,6,-1,6,-1,6,6,1]
private theorem k465_14 : ClosedSkeleton12 w465_14 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w465_14 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w465_14 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w465_14 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w465_14 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w465_14 28 (by decide +kernel))
def bucket465 : List (List Int) := [w465_0,w465_1,w465_2,w465_3,w465_4,w465_5,w465_6,w465_7,w465_8,w465_9,w465_10,w465_11,w465_12,w465_13,w465_14]
private theorem cov465 : dfaShardWords suffix465 6 = bucket465 := by decide +kernel
theorem close465 (v : List Int) (hv : v ∈ dfaShardWords suffix465 6) : ClosedSkeleton12 v := by
  rw [cov465] at hv
  simp only [bucket465,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k465_0
  · exact hv.symm ▸ k465_1
  · exact hv.symm ▸ k465_2
  · exact hv.symm ▸ k465_3
  · exact hv.symm ▸ k465_4
  · exact hv.symm ▸ k465_5
  · exact hv.symm ▸ k465_6
  · exact hv.symm ▸ k465_7
  · exact hv.symm ▸ k465_8
  · exact hv.symm ▸ k465_9
  · exact hv.symm ▸ k465_10
  · exact hv.symm ▸ k465_11
  · exact hv.symm ▸ k465_12
  · exact hv.symm ▸ k465_13
  · exact hv.symm ▸ k465_14
#print axioms close465
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix466 : List Int := [1,6,-1,6,6,1]
private def w466_0 : List Int := [-6,-6,-1,-6,-6,1,1,6,-1,6,6,1]
private theorem k466_0 : ClosedSkeleton12 w466_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w466_1 : List Int := [-6,-6,-1,6,6,1,1,6,-1,6,6,1]
private theorem k466_1 : ClosedSkeleton12 w466_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w466_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w466_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w466_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w466_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w466_1 28 (by decide +kernel))
private def w466_2 : List Int := [1,1,-6,-1,-1,-6,1,6,-1,6,6,1]
private theorem k466_2 : ClosedSkeleton12 w466_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w466_3 : List Int := [1,-6,-1,6,-1,6,1,6,-1,6,6,1]
private theorem k466_3 : ClosedSkeleton12 w466_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w466_4 : List Int := [1,-6,1,6,-1,6,1,6,-1,6,6,1]
private theorem k466_4 : ClosedSkeleton12 w466_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w466_5 : List Int := [-6,-1,-6,-6,1,6,1,6,-1,6,6,1]
private theorem k466_5 : ClosedSkeleton12 w466_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w466_6 : List Int := [-1,6,6,1,6,6,1,6,-1,6,6,1]
private theorem k466_6 : ClosedSkeleton12 w466_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket466 : List (List Int) := [w466_0,w466_1,w466_2,w466_3,w466_4,w466_5,w466_6]
private theorem cov466 : dfaShardWords suffix466 6 = bucket466 := by decide +kernel
theorem close466 (v : List Int) (hv : v ∈ dfaShardWords suffix466 6) : ClosedSkeleton12 v := by
  rw [cov466] at hv
  simp only [bucket466,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k466_0
  · exact hv.symm ▸ k466_1
  · exact hv.symm ▸ k466_2
  · exact hv.symm ▸ k466_3
  · exact hv.symm ▸ k466_4
  · exact hv.symm ▸ k466_5
  · exact hv.symm ▸ k466_6
#print axioms close466
end AK3.Cost13.Batch
