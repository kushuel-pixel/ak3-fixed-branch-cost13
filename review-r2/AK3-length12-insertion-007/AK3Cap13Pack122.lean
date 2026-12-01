import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix491 : List Int := [-6,-6,-1,-1,-1,-6]
private def w491_0 : List Int := [6,-1,-6,1,-6,-1,-6,-6,-1,-1,-1,-6]
private theorem k491_0 : ClosedSkeleton12 w491_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w491_1 : List Int := [6,-1,6,1,-6,-1,-6,-6,-1,-1,-1,-6]
private theorem k491_1 : ClosedSkeleton12 w491_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w491_2 : List Int := [-1,-6,-1,-1,6,-1,-6,-6,-1,-1,-1,-6]
private theorem k491_2 : ClosedSkeleton12 w491_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w491_3 : List Int := [6,1,6,-1,-6,1,-6,-6,-1,-1,-1,-6]
private theorem k491_3 : ClosedSkeleton12 w491_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w491_4 : List Int := [1,-6,-1,-1,6,1,-6,-6,-1,-1,-1,-6]
private theorem k491_4 : ClosedSkeleton12 w491_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w491_5 : List Int := [1,-6,1,1,6,1,-6,-6,-1,-1,-1,-6]
private theorem k491_5 : ClosedSkeleton12 w491_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w491_6 : List Int := [-1,6,1,-6,-1,-6,-6,-6,-1,-1,-1,-6]
private theorem k491_6 : ClosedSkeleton12 w491_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w491_7 : List Int := [-1,6,1,6,-1,-6,-6,-6,-1,-1,-1,-6]
private theorem k491_7 : ClosedSkeleton12 w491_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w491_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w491_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w491_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w491_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w491_7 28 (by decide +kernel))
private def w491_8 : List Int := [1,6,-1,-6,1,-6,-6,-6,-1,-1,-1,-6]
private theorem k491_8 : ClosedSkeleton12 w491_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w491_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w491_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w491_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w491_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w491_8 28 (by decide +kernel))
private def w491_9 : List Int := [6,6,1,1,-6,-6,-6,-6,-1,-1,-1,-6]
private theorem k491_9 : ClosedSkeleton12 w491_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket491 : List (List Int) := [w491_0,w491_1,w491_2,w491_3,w491_4,w491_5,w491_6,w491_7,w491_8,w491_9]
private theorem cov491 : dfaShardWords suffix491 6 = bucket491 := by decide +kernel
theorem close491 (v : List Int) (hv : v ∈ dfaShardWords suffix491 6) : ClosedSkeleton12 v := by
  rw [cov491] at hv
  simp only [bucket491,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k491_0
  · exact hv.symm ▸ k491_1
  · exact hv.symm ▸ k491_2
  · exact hv.symm ▸ k491_3
  · exact hv.symm ▸ k491_4
  · exact hv.symm ▸ k491_5
  · exact hv.symm ▸ k491_6
  · exact hv.symm ▸ k491_7
  · exact hv.symm ▸ k491_8
  · exact hv.symm ▸ k491_9
#print axioms close491
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix492 : List Int := [-1,6,-1,-1,-1,-6]
private def w492_0 : List Int := [-6,-6,-6,-1,-1,-1,-1,6,-1,-1,-1,-6]
private theorem k492_0 : ClosedSkeleton12 w492_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w492_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w492_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w492_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w492_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w492_0 28 (by decide +kernel))
private def w492_1 : List Int := [6,6,6,-1,-1,-1,-1,6,-1,-1,-1,-6]
private theorem k492_1 : ClosedSkeleton12 w492_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w492_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w492_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w492_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w492_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w492_1 28 (by decide +kernel))
private def w492_2 : List Int := [-6,-1,-6,-6,-1,-1,-1,6,-1,-1,-1,-6]
private theorem k492_2 : ClosedSkeleton12 w492_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w492_3 : List Int := [-1,-1,-6,-6,-6,-1,-1,6,-1,-1,-1,-6]
private theorem k492_3 : ClosedSkeleton12 w492_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w492_4 : List Int := [1,6,6,-1,6,-1,-1,6,-1,-1,-1,-6]
private theorem k492_4 : ClosedSkeleton12 w492_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w492_5 : List Int := [1,6,6,1,6,-1,-1,6,-1,-1,-1,-6]
private theorem k492_5 : ClosedSkeleton12 w492_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w492_6 : List Int := [-1,-1,6,6,6,-1,-1,6,-1,-1,-1,-6]
private theorem k492_6 : ClosedSkeleton12 w492_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w492_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w492_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w492_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w492_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w492_6 28 (by decide +kernel))
private def w492_7 : List Int := [6,-1,-6,-1,-1,-6,-1,6,-1,-1,-1,-6]
private theorem k492_7 : ClosedSkeleton12 w492_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w492_8 : List Int := [6,-1,6,-1,-1,-6,-1,6,-1,-1,-1,-6]
private theorem k492_8 : ClosedSkeleton12 w492_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w492_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w492_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w492_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w492_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w492_8 28 (by decide +kernel))
private def w492_9 : List Int := [-6,-6,-1,-6,1,-6,-1,6,-1,-1,-1,-6]
private theorem k492_9 : ClosedSkeleton12 w492_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w492_10 : List Int := [-6,-6,-1,6,1,-6,-1,6,-1,-1,-1,-6]
private theorem k492_10 : ClosedSkeleton12 w492_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w492_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w492_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w492_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w492_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w492_10 28 (by decide +kernel))
private def w492_11 : List Int := [-6,-1,-1,-1,-6,-6,-1,6,-1,-1,-1,-6]
private theorem k492_11 : ClosedSkeleton12 w492_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w492_12 : List Int := [-6,1,1,1,-6,-6,-1,6,-1,-1,-1,-6]
private theorem k492_12 : ClosedSkeleton12 w492_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w492_13 : List Int := [1,1,-6,1,-6,-6,-1,6,-1,-1,-1,-6]
private theorem k492_13 : ClosedSkeleton12 w492_13 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w492_13 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w492_13 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w492_13 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w492_13 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w492_13 28 (by decide +kernel))
private def w492_14 : List Int := [6,-1,-1,-1,6,6,-1,6,-1,-1,-1,-6]
private theorem k492_14 : ClosedSkeleton12 w492_14 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w492_14 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w492_14 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w492_14 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w492_14 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w492_14 28 (by decide +kernel))
private def w492_15 : List Int := [6,1,1,1,6,6,-1,6,-1,-1,-1,-6]
private theorem k492_15 : ClosedSkeleton12 w492_15 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket492 : List (List Int) := [w492_0,w492_1,w492_2,w492_3,w492_4,w492_5,w492_6,w492_7,w492_8,w492_9,w492_10,w492_11,w492_12,w492_13,w492_14,w492_15]
private theorem cov492 : dfaShardWords suffix492 6 = bucket492 := by decide +kernel
theorem close492 (v : List Int) (hv : v ∈ dfaShardWords suffix492 6) : ClosedSkeleton12 v := by
  rw [cov492] at hv
  simp only [bucket492,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k492_0
  · exact hv.symm ▸ k492_1
  · exact hv.symm ▸ k492_2
  · exact hv.symm ▸ k492_3
  · exact hv.symm ▸ k492_4
  · exact hv.symm ▸ k492_5
  · exact hv.symm ▸ k492_6
  · exact hv.symm ▸ k492_7
  · exact hv.symm ▸ k492_8
  · exact hv.symm ▸ k492_9
  · exact hv.symm ▸ k492_10
  · exact hv.symm ▸ k492_11
  · exact hv.symm ▸ k492_12
  · exact hv.symm ▸ k492_13
  · exact hv.symm ▸ k492_14
  · exact hv.symm ▸ k492_15
#print axioms close492
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix493 : List Int := [1,6,-1,-1,-1,-6]
private def w493_0 : List Int := [-6,-1,-6,-6,1,1,1,6,-1,-1,-1,-6]
private theorem k493_0 : ClosedSkeleton12 w493_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w493_1 : List Int := [-1,6,6,1,6,1,1,6,-1,-1,-1,-6]
private theorem k493_1 : ClosedSkeleton12 w493_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w493_2 : List Int := [1,6,-1,-1,-1,-6,1,6,-1,-1,-1,-6]
private theorem k493_2 : ClosedSkeleton12 w493_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w493_3 : List Int := [-6,-6,1,6,-1,-6,1,6,-1,-1,-1,-6]
private theorem k493_3 : ClosedSkeleton12 w493_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w493_4 : List Int := [1,6,1,1,1,-6,1,6,-1,-1,-1,-6]
private theorem k493_4 : ClosedSkeleton12 w493_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w493_5 : List Int := [6,1,6,1,1,-6,1,6,-1,-1,-1,-6]
private theorem k493_5 : ClosedSkeleton12 w493_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w493_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w493_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w493_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w493_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w493_5 28 (by decide +kernel))
private def w493_6 : List Int := [-1,-1,-6,-1,-6,-6,1,6,-1,-1,-1,-6]
private theorem k493_6 : ClosedSkeleton12 w493_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w493_7 : List Int := [-1,-1,-6,1,-6,-6,1,6,-1,-1,-1,-6]
private theorem k493_7 : ClosedSkeleton12 w493_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w493_8 : List Int := [1,-6,-1,-1,-1,6,1,6,-1,-1,-1,-6]
private theorem k493_8 : ClosedSkeleton12 w493_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w493_9 : List Int := [1,-6,1,1,1,6,1,6,-1,-1,-1,-6]
private theorem k493_9 : ClosedSkeleton12 w493_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket493 : List (List Int) := [w493_0,w493_1,w493_2,w493_3,w493_4,w493_5,w493_6,w493_7,w493_8,w493_9]
private theorem cov493 : dfaShardWords suffix493 6 = bucket493 := by decide +kernel
theorem close493 (v : List Int) (hv : v ∈ dfaShardWords suffix493 6) : ClosedSkeleton12 v := by
  rw [cov493] at hv
  simp only [bucket493,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k493_0
  · exact hv.symm ▸ k493_1
  · exact hv.symm ▸ k493_2
  · exact hv.symm ▸ k493_3
  · exact hv.symm ▸ k493_4
  · exact hv.symm ▸ k493_5
  · exact hv.symm ▸ k493_6
  · exact hv.symm ▸ k493_7
  · exact hv.symm ▸ k493_8
  · exact hv.symm ▸ k493_9
#print axioms close493
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix494 : List Int := [6,6,-1,-1,-1,-6]
private def w494_0 : List Int := [6,6,-1,-1,-1,-1,6,6,-1,-1,-1,-6]
private theorem k494_0 : ClosedSkeleton12 w494_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w494_1 : List Int := [-1,6,6,-1,-1,-1,6,6,-1,-1,-1,-6]
private theorem k494_1 : ClosedSkeleton12 w494_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w494_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w494_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w494_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w494_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w494_1 28 (by decide +kernel))
private def w494_2 : List Int := [-6,-1,6,1,-6,-1,6,6,-1,-1,-1,-6]
private theorem k494_2 : ClosedSkeleton12 w494_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w494_3 : List Int := [6,-1,-6,1,6,-1,6,6,-1,-1,-1,-6]
private theorem k494_3 : ClosedSkeleton12 w494_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w494_4 : List Int := [6,-1,6,1,6,-1,6,6,-1,-1,-1,-6]
private theorem k494_4 : ClosedSkeleton12 w494_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w494_5 : List Int := [-1,-1,-1,6,6,-1,6,6,-1,-1,-1,-6]
private theorem k494_5 : ClosedSkeleton12 w494_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w494_5 4 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w494_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w494_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w494_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w494_5 28 (by decide +kernel))
private def w494_6 : List Int := [1,1,1,6,6,-1,6,6,-1,-1,-1,-6]
private theorem k494_6 : ClosedSkeleton12 w494_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w494_7 : List Int := [-1,6,6,1,1,1,6,6,-1,-1,-1,-6]
private theorem k494_7 : ClosedSkeleton12 w494_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w494_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w494_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w494_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w494_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w494_7 28 (by decide +kernel))
private def w494_8 : List Int := [-6,-6,-6,-6,1,1,6,6,-1,-1,-1,-6]
private theorem k494_8 : ClosedSkeleton12 w494_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w494_9 : List Int := [-6,1,6,-1,-6,1,6,6,-1,-1,-1,-6]
private theorem k494_9 : ClosedSkeleton12 w494_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w494_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w494_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w494_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w494_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w494_9 28 (by decide +kernel))
private def w494_10 : List Int := [-6,1,6,1,-6,1,6,6,-1,-1,-1,-6]
private theorem k494_10 : ClosedSkeleton12 w494_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w494_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w494_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w494_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w494_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w494_10 28 (by decide +kernel))
private def w494_11 : List Int := [6,1,-6,-1,6,1,6,6,-1,-1,-1,-6]
private theorem k494_11 : ClosedSkeleton12 w494_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w494_12 : List Int := [-1,6,1,-6,-1,6,6,6,-1,-1,-1,-6]
private theorem k494_12 : ClosedSkeleton12 w494_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w494_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w494_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w494_12 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w494_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w494_12 28 (by decide +kernel))
private def w494_13 : List Int := [-1,6,1,6,-1,6,6,6,-1,-1,-1,-6]
private theorem k494_13 : ClosedSkeleton12 w494_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w494_14 : List Int := [1,6,-1,-6,1,6,6,6,-1,-1,-1,-6]
private theorem k494_14 : ClosedSkeleton12 w494_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w494_15 : List Int := [-1,-1,-1,-1,6,6,6,6,-1,-1,-1,-6]
private theorem k494_15 : ClosedSkeleton12 w494_15 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w494_15 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w494_15 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w494_15 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w494_15 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w494_15 28 (by decide +kernel))
private def w494_16 : List Int := [-6,1,1,6,6,6,6,6,-1,-1,-1,-6]
private theorem k494_16 : ClosedSkeleton12 w494_16 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket494 : List (List Int) := [w494_0,w494_1,w494_2,w494_3,w494_4,w494_5,w494_6,w494_7,w494_8,w494_9,w494_10,w494_11,w494_12,w494_13,w494_14,w494_15,w494_16]
private theorem cov494 : dfaShardWords suffix494 6 = bucket494 := by decide +kernel
theorem close494 (v : List Int) (hv : v ∈ dfaShardWords suffix494 6) : ClosedSkeleton12 v := by
  rw [cov494] at hv
  simp only [bucket494,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k494_0
  · exact hv.symm ▸ k494_1
  · exact hv.symm ▸ k494_2
  · exact hv.symm ▸ k494_3
  · exact hv.symm ▸ k494_4
  · exact hv.symm ▸ k494_5
  · exact hv.symm ▸ k494_6
  · exact hv.symm ▸ k494_7
  · exact hv.symm ▸ k494_8
  · exact hv.symm ▸ k494_9
  · exact hv.symm ▸ k494_10
  · exact hv.symm ▸ k494_11
  · exact hv.symm ▸ k494_12
  · exact hv.symm ▸ k494_13
  · exact hv.symm ▸ k494_14
  · exact hv.symm ▸ k494_15
  · exact hv.symm ▸ k494_16
#print axioms close494
end AK3.Cost13.Batch
