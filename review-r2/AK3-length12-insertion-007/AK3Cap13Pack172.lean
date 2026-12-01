import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix692 : List Int := [-6,-6,-6,1,-6,-6]
private def w692_0 : List Int := [-6,-1,-1,-1,-1,-1,-6,-6,-6,1,-6,-6]
private theorem k692_0 : ClosedSkeleton12 w692_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w692_1 : List Int := [-1,-1,-1,-1,-6,-1,-6,-6,-6,1,-6,-6]
private theorem k692_1 : ClosedSkeleton12 w692_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w692_2 : List Int := [6,6,6,6,6,1,-6,-6,-6,1,-6,-6]
private theorem k692_2 : ClosedSkeleton12 w692_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w692_3 : List Int := [-6,1,6,-1,-1,-6,-6,-6,-6,1,-6,-6]
private theorem k692_3 : ClosedSkeleton12 w692_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w692_4 : List Int := [6,6,1,6,-1,-6,-6,-6,-6,1,-6,-6]
private theorem k692_4 : ClosedSkeleton12 w692_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w692_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w692_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w692_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w692_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w692_4 28 (by decide +kernel))
private def w692_5 : List Int := [-6,1,6,1,1,-6,-6,-6,-6,1,-6,-6]
private theorem k692_5 : ClosedSkeleton12 w692_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w692_6 : List Int := [6,6,1,6,1,-6,-6,-6,-6,1,-6,-6]
private theorem k692_6 : ClosedSkeleton12 w692_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w692_7 : List Int := [-1,-6,-1,-6,-6,-6,-6,-6,-6,1,-6,-6]
private theorem k692_7 : ClosedSkeleton12 w692_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket692 : List (List Int) := [w692_0,w692_1,w692_2,w692_3,w692_4,w692_5,w692_6,w692_7]
private theorem cov692 : dfaShardWords suffix692 6 = bucket692 := by decide +kernel
theorem close692 (v : List Int) (hv : v ∈ dfaShardWords suffix692 6) : ClosedSkeleton12 v := by
  rw [cov692] at hv
  simp only [bucket692,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k692_0
  · exact hv.symm ▸ k692_1
  · exact hv.symm ▸ k692_2
  · exact hv.symm ▸ k692_3
  · exact hv.symm ▸ k692_4
  · exact hv.symm ▸ k692_5
  · exact hv.symm ▸ k692_6
  · exact hv.symm ▸ k692_7
#print axioms close692
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix693 : List Int := [-1,-1,6,1,-6,-6]
private def w693_0 : List Int := [1,6,1,6,-1,-1,-1,-1,6,1,-6,-6]
private theorem k693_0 : ClosedSkeleton12 w693_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w693_1 : List Int := [6,1,6,6,-1,-1,-1,-1,6,1,-6,-6]
private theorem k693_1 : ClosedSkeleton12 w693_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w693_2 : List Int := [6,6,-1,-1,-6,-1,-1,-1,6,1,-6,-6]
private theorem k693_2 : ClosedSkeleton12 w693_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w693_3 : List Int := [-1,6,6,-1,-6,-1,-1,-1,6,1,-6,-6]
private theorem k693_3 : ClosedSkeleton12 w693_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w693_4 : List Int := [-6,-1,-1,6,6,-1,-1,-1,6,1,-6,-6]
private theorem k693_4 : ClosedSkeleton12 w693_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w693_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w693_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w693_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w693_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w693_4 28 (by decide +kernel))
private def w693_5 : List Int := [6,6,-1,-6,-1,-6,-1,-1,6,1,-6,-6]
private theorem k693_5 : ClosedSkeleton12 w693_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w693_6 : List Int := [-6,-1,-6,1,1,-6,-1,-1,6,1,-6,-6]
private theorem k693_6 : ClosedSkeleton12 w693_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w693_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w693_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w693_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w693_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w693_6 28 (by decide +kernel))
private def w693_7 : List Int := [-1,-1,6,-1,-6,-6,-1,-1,6,1,-6,-6]
private theorem k693_7 : ClosedSkeleton12 w693_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w693_8 : List Int := [6,1,6,-1,-1,6,-1,-1,6,1,-6,-6]
private theorem k693_8 : ClosedSkeleton12 w693_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w693_9 : List Int := [-6,-6,1,6,1,6,-1,-1,6,1,-6,-6]
private theorem k693_9 : ClosedSkeleton12 w693_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w693_10 : List Int := [1,1,6,-1,6,6,-1,-1,6,1,-6,-6]
private theorem k693_10 : ClosedSkeleton12 w693_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket693 : List (List Int) := [w693_0,w693_1,w693_2,w693_3,w693_4,w693_5,w693_6,w693_7,w693_8,w693_9,w693_10]
private theorem cov693 : dfaShardWords suffix693 6 = bucket693 := by decide +kernel
theorem close693 (v : List Int) (hv : v ∈ dfaShardWords suffix693 6) : ClosedSkeleton12 v := by
  rw [cov693] at hv
  simp only [bucket693,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k693_0
  · exact hv.symm ▸ k693_1
  · exact hv.symm ▸ k693_2
  · exact hv.symm ▸ k693_3
  · exact hv.symm ▸ k693_4
  · exact hv.symm ▸ k693_5
  · exact hv.symm ▸ k693_6
  · exact hv.symm ▸ k693_7
  · exact hv.symm ▸ k693_8
  · exact hv.symm ▸ k693_9
  · exact hv.symm ▸ k693_10
#print axioms close693
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix694 : List Int := [-6,-1,6,1,-6,-6]
private def w694_0 : List Int := [6,6,6,6,-1,-1,-6,-1,6,1,-6,-6]
private theorem k694_0 : ClosedSkeleton12 w694_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w694_1 : List Int := [-6,-6,-1,-6,-6,-1,-6,-1,6,1,-6,-6]
private theorem k694_1 : ClosedSkeleton12 w694_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w694_2 : List Int := [-6,-6,-1,6,6,-1,-6,-1,6,1,-6,-6]
private theorem k694_2 : ClosedSkeleton12 w694_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w694_3 : List Int := [-6,-6,1,1,1,1,-6,-1,6,1,-6,-6]
private theorem k694_3 : ClosedSkeleton12 w694_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w694_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w694_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w694_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w694_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w694_3 28 (by decide +kernel))
private def w694_4 : List Int := [6,1,1,-6,1,1,-6,-1,6,1,-6,-6]
private theorem k694_4 : ClosedSkeleton12 w694_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w694_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w694_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w694_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w694_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w694_4 28 (by decide +kernel))
private def w694_5 : List Int := [6,1,1,6,1,1,-6,-1,6,1,-6,-6]
private theorem k694_5 : ClosedSkeleton12 w694_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w694_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w694_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w694_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w694_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w694_5 28 (by decide +kernel))
private def w694_6 : List Int := [-1,-6,-1,-1,-6,1,-6,-1,6,1,-6,-6]
private theorem k694_6 : ClosedSkeleton12 w694_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w694_7 : List Int := [-1,-1,-1,-6,-6,1,-6,-1,6,1,-6,-6]
private theorem k694_7 : ClosedSkeleton12 w694_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w694_8 : List Int := [1,1,1,-6,-6,1,-6,-1,6,1,-6,-6]
private theorem k694_8 : ClosedSkeleton12 w694_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w694_9 : List Int := [-6,-1,6,1,6,1,-6,-1,6,1,-6,-6]
private theorem k694_9 : ClosedSkeleton12 w694_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w694_10 : List Int := [-1,-1,6,-1,-1,-6,-6,-1,6,1,-6,-6]
private theorem k694_10 : ClosedSkeleton12 w694_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w694_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w694_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w694_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w694_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w694_10 28 (by decide +kernel))
private def w694_11 : List Int := [-1,6,-1,6,-1,-6,-6,-1,6,1,-6,-6]
private theorem k694_11 : ClosedSkeleton12 w694_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w694_12 : List Int := [1,-6,-1,-6,1,-6,-6,-1,6,1,-6,-6]
private theorem k694_12 : ClosedSkeleton12 w694_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w694_13 : List Int := [1,-6,1,-6,1,-6,-6,-1,6,1,-6,-6]
private theorem k694_13 : ClosedSkeleton12 w694_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w694_14 : List Int := [6,-1,-1,-6,-6,-6,-6,-1,6,1,-6,-6]
private theorem k694_14 : ClosedSkeleton12 w694_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket694 : List (List Int) := [w694_0,w694_1,w694_2,w694_3,w694_4,w694_5,w694_6,w694_7,w694_8,w694_9,w694_10,w694_11,w694_12,w694_13,w694_14]
private theorem cov694 : dfaShardWords suffix694 6 = bucket694 := by decide +kernel
theorem close694 (v : List Int) (hv : v ∈ dfaShardWords suffix694 6) : ClosedSkeleton12 v := by
  rw [cov694] at hv
  simp only [bucket694,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k694_0
  · exact hv.symm ▸ k694_1
  · exact hv.symm ▸ k694_2
  · exact hv.symm ▸ k694_3
  · exact hv.symm ▸ k694_4
  · exact hv.symm ▸ k694_5
  · exact hv.symm ▸ k694_6
  · exact hv.symm ▸ k694_7
  · exact hv.symm ▸ k694_8
  · exact hv.symm ▸ k694_9
  · exact hv.symm ▸ k694_10
  · exact hv.symm ▸ k694_11
  · exact hv.symm ▸ k694_12
  · exact hv.symm ▸ k694_13
  · exact hv.symm ▸ k694_14
#print axioms close694
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix695 : List Int := [6,-1,6,1,-6,-6]
private def w695_0 : List Int := [-1,-1,-6,-6,-1,-1,6,-1,6,1,-6,-6]
private theorem k695_0 : ClosedSkeleton12 w695_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w695_1 : List Int := [-6,1,-6,-1,-6,-1,6,-1,6,1,-6,-6]
private theorem k695_1 : ClosedSkeleton12 w695_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w695_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w695_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w695_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w695_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w695_1 28 gates3 roots3) links3 (by decide +kernel)))
private def w695_2 : List Int := [6,1,-6,1,-6,-1,6,-1,6,1,-6,-6]
private theorem k695_2 : ClosedSkeleton12 w695_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w695_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w695_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w695_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w695_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w695_2 28 (by decide +kernel))
private def w695_3 : List Int := [-6,-1,-6,-1,6,-1,6,-1,6,1,-6,-6]
private theorem k695_3 : ClosedSkeleton12 w695_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w695_4 : List Int := [-1,6,1,1,6,-1,6,-1,6,1,-6,-6]
private theorem k695_4 : ClosedSkeleton12 w695_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w695_5 : List Int := [1,-6,-1,-1,-6,1,6,-1,6,1,-6,-6]
private theorem k695_5 : ClosedSkeleton12 w695_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w695_6 : List Int := [1,-6,1,1,-6,1,6,-1,6,1,-6,-6]
private theorem k695_6 : ClosedSkeleton12 w695_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w695_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w695_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w695_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w695_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w695_6 28 (by decide +kernel))
private def w695_7 : List Int := [-6,-1,6,-1,6,1,6,-1,6,1,-6,-6]
private theorem k695_7 : ClosedSkeleton12 w695_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w695_8 : List Int := [1,6,6,6,6,1,6,-1,6,1,-6,-6]
private theorem k695_8 : ClosedSkeleton12 w695_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w695_9 : List Int := [6,-1,-6,-6,-1,6,6,-1,6,1,-6,-6]
private theorem k695_9 : ClosedSkeleton12 w695_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w695_10 : List Int := [6,-1,6,6,-1,6,6,-1,6,1,-6,-6]
private theorem k695_10 : ClosedSkeleton12 w695_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w695_11 : List Int := [6,1,1,1,1,6,6,-1,6,1,-6,-6]
private theorem k695_11 : ClosedSkeleton12 w695_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w695_12 : List Int := [-1,-6,1,-6,1,6,6,-1,6,1,-6,-6]
private theorem k695_12 : ClosedSkeleton12 w695_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket695 : List (List Int) := [w695_0,w695_1,w695_2,w695_3,w695_4,w695_5,w695_6,w695_7,w695_8,w695_9,w695_10,w695_11,w695_12]
private theorem cov695 : dfaShardWords suffix695 6 = bucket695 := by decide +kernel
theorem close695 (v : List Int) (hv : v ∈ dfaShardWords suffix695 6) : ClosedSkeleton12 v := by
  rw [cov695] at hv
  simp only [bucket695,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k695_0
  · exact hv.symm ▸ k695_1
  · exact hv.symm ▸ k695_2
  · exact hv.symm ▸ k695_3
  · exact hv.symm ▸ k695_4
  · exact hv.symm ▸ k695_5
  · exact hv.symm ▸ k695_6
  · exact hv.symm ▸ k695_7
  · exact hv.symm ▸ k695_8
  · exact hv.symm ▸ k695_9
  · exact hv.symm ▸ k695_10
  · exact hv.symm ▸ k695_11
  · exact hv.symm ▸ k695_12
#print axioms close695
end AK3.Cost13.Batch
