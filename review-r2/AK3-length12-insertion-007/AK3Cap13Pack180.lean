import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix724 : List Int := [-6,1,-6,-6,-6,-6]
private def w724_0 : List Int := [6,1,-6,-6,-1,-1,-6,1,-6,-6,-6,-6]
private theorem k724_0 : ClosedSkeleton12 w724_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w724_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w724_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w724_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w724_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w724_0 28 (by decide +kernel))
private def w724_1 : List Int := [1,6,6,-1,-6,-1,-6,1,-6,-6,-6,-6]
private theorem k724_1 : ClosedSkeleton12 w724_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w724_2 : List Int := [1,6,6,1,-6,-1,-6,1,-6,-6,-6,-6]
private theorem k724_2 : ClosedSkeleton12 w724_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w724_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w724_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w724_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w724_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w724_2 28 (by decide +kernel))
private def w724_3 : List Int := [1,1,1,1,6,-1,-6,1,-6,-6,-6,-6]
private theorem k724_3 : ClosedSkeleton12 w724_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w724_4 : List Int := [1,-6,-1,-6,1,1,-6,1,-6,-6,-6,-6]
private theorem k724_4 : ClosedSkeleton12 w724_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w724_5 : List Int := [1,-6,1,-6,1,1,-6,1,-6,-6,-6,-6]
private theorem k724_5 : ClosedSkeleton12 w724_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w724_6 : List Int := [6,-1,-1,-6,-6,1,-6,1,-6,-6,-6,-6]
private theorem k724_6 : ClosedSkeleton12 w724_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w724_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w724_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w724_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w724_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w724_6 28 (by decide +kernel))
private def w724_7 : List Int := [-6,-6,-1,-1,6,1,-6,1,-6,-6,-6,-6]
private theorem k724_7 : ClosedSkeleton12 w724_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w724_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w724_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w724_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w724_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w724_7 28 (by decide +kernel))
private def w724_8 : List Int := [6,1,-6,-1,-1,-6,-6,1,-6,-6,-6,-6]
private theorem k724_8 : ClosedSkeleton12 w724_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w724_9 : List Int := [6,6,1,-6,-1,-6,-6,1,-6,-6,-6,-6]
private theorem k724_9 : ClosedSkeleton12 w724_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w724_10 : List Int := [-6,1,-6,1,1,-6,-6,1,-6,-6,-6,-6]
private theorem k724_10 : ClosedSkeleton12 w724_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w724_11 : List Int := [-6,-6,1,-6,1,-6,-6,1,-6,-6,-6,-6]
private theorem k724_11 : ClosedSkeleton12 w724_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w724_12 : List Int := [1,1,6,-1,-6,-6,-6,1,-6,-6,-6,-6]
private theorem k724_12 : ClosedSkeleton12 w724_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w724_13 : List Int := [1,6,-1,-6,-6,-6,-6,1,-6,-6,-6,-6]
private theorem k724_13 : ClosedSkeleton12 w724_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket724 : List (List Int) := [w724_0,w724_1,w724_2,w724_3,w724_4,w724_5,w724_6,w724_7,w724_8,w724_9,w724_10,w724_11,w724_12,w724_13]
private theorem cov724 : dfaShardWords suffix724 6 = bucket724 := by decide +kernel
theorem close724 (v : List Int) (hv : v ∈ dfaShardWords suffix724 6) : ClosedSkeleton12 v := by
  rw [cov724] at hv
  simp only [bucket724,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k724_0
  · exact hv.symm ▸ k724_1
  · exact hv.symm ▸ k724_2
  · exact hv.symm ▸ k724_3
  · exact hv.symm ▸ k724_4
  · exact hv.symm ▸ k724_5
  · exact hv.symm ▸ k724_6
  · exact hv.symm ▸ k724_7
  · exact hv.symm ▸ k724_8
  · exact hv.symm ▸ k724_9
  · exact hv.symm ▸ k724_10
  · exact hv.symm ▸ k724_11
  · exact hv.symm ▸ k724_12
  · exact hv.symm ▸ k724_13
#print axioms close724
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix725 : List Int := [6,1,-6,-6,-6,-6]
private def w725_0 : List Int := [1,6,1,6,-1,-1,6,1,-6,-6,-6,-6]
private theorem k725_0 : ClosedSkeleton12 w725_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w725_1 : List Int := [6,1,6,6,-1,-1,6,1,-6,-6,-6,-6]
private theorem k725_1 : ClosedSkeleton12 w725_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w725_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w725_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w725_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w725_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w725_1 28 (by decide +kernel))
private def w725_2 : List Int := [6,6,-1,-1,-6,-1,6,1,-6,-6,-6,-6]
private theorem k725_2 : ClosedSkeleton12 w725_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w725_3 : List Int := [-1,6,6,-1,-6,-1,6,1,-6,-6,-6,-6]
private theorem k725_3 : ClosedSkeleton12 w725_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w725_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w725_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w725_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w725_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w725_3 28 (by decide +kernel))
private def w725_4 : List Int := [-6,-1,-1,6,6,-1,6,1,-6,-6,-6,-6]
private theorem k725_4 : ClosedSkeleton12 w725_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w725_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w725_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w725_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w725_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w725_4 28 (by decide +kernel))
private def w725_5 : List Int := [-1,-6,-1,-6,1,1,6,1,-6,-6,-6,-6]
private theorem k725_5 : ClosedSkeleton12 w725_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w725_6 : List Int := [-6,1,6,6,1,1,6,1,-6,-6,-6,-6]
private theorem k725_6 : ClosedSkeleton12 w725_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w725_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w725_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w725_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w725_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w725_6 28 (by decide +kernel))
private def w725_7 : List Int := [-6,-6,-1,-1,-6,1,6,1,-6,-6,-6,-6]
private theorem k725_7 : ClosedSkeleton12 w725_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w725_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w725_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w725_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w725_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w725_7 28 (by decide +kernel))
private def w725_8 : List Int := [1,-6,-6,1,6,1,6,1,-6,-6,-6,-6]
private theorem k725_8 : ClosedSkeleton12 w725_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w725_9 : List Int := [6,-1,-1,6,6,1,6,1,-6,-6,-6,-6]
private theorem k725_9 : ClosedSkeleton12 w725_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w725_10 : List Int := [6,1,6,-1,-1,6,6,1,-6,-6,-6,-6]
private theorem k725_10 : ClosedSkeleton12 w725_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w725_11 : List Int := [-6,-6,1,6,1,6,6,1,-6,-6,-6,-6]
private theorem k725_11 : ClosedSkeleton12 w725_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w725_12 : List Int := [1,1,6,-1,6,6,6,1,-6,-6,-6,-6]
private theorem k725_12 : ClosedSkeleton12 w725_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket725 : List (List Int) := [w725_0,w725_1,w725_2,w725_3,w725_4,w725_5,w725_6,w725_7,w725_8,w725_9,w725_10,w725_11,w725_12]
private theorem cov725 : dfaShardWords suffix725 6 = bucket725 := by decide +kernel
theorem close725 (v : List Int) (hv : v ∈ dfaShardWords suffix725 6) : ClosedSkeleton12 v := by
  rw [cov725] at hv
  simp only [bucket725,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k725_0
  · exact hv.symm ▸ k725_1
  · exact hv.symm ▸ k725_2
  · exact hv.symm ▸ k725_3
  · exact hv.symm ▸ k725_4
  · exact hv.symm ▸ k725_5
  · exact hv.symm ▸ k725_6
  · exact hv.symm ▸ k725_7
  · exact hv.symm ▸ k725_8
  · exact hv.symm ▸ k725_9
  · exact hv.symm ▸ k725_10
  · exact hv.symm ▸ k725_11
  · exact hv.symm ▸ k725_12
#print axioms close725
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix726 : List Int := [-1,-6,-6,-6,-6,-6]
private def w726_0 : List Int := [1,1,6,6,-1,-1,-1,-6,-6,-6,-6,-6]
private theorem k726_0 : ClosedSkeleton12 w726_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w726_1 : List Int := [-6,1,6,-1,-6,-1,-1,-6,-6,-6,-6,-6]
private theorem k726_1 : ClosedSkeleton12 w726_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w726_2 : List Int := [-6,1,6,1,-6,-1,-1,-6,-6,-6,-6,-6]
private theorem k726_2 : ClosedSkeleton12 w726_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w726_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w726_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w726_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w726_2 22 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (rejects_sound w726_2 28 (by decide +kernel))
private def w726_3 : List Int := [6,1,-6,-1,6,-1,-1,-6,-6,-6,-6,-6]
private theorem k726_3 : ClosedSkeleton12 w726_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w726_4 : List Int := [1,-6,-1,6,-1,-6,-1,-6,-6,-6,-6,-6]
private theorem k726_4 : ClosedSkeleton12 w726_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w726_5 : List Int := [1,-6,1,6,-1,-6,-1,-6,-6,-6,-6,-6]
private theorem k726_5 : ClosedSkeleton12 w726_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w726_6 : List Int := [-6,-1,-6,-6,1,-6,-1,-6,-6,-6,-6,-6]
private theorem k726_6 : ClosedSkeleton12 w726_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w726_7 : List Int := [1,6,1,-6,-1,6,-1,-6,-6,-6,-6,-6]
private theorem k726_7 : ClosedSkeleton12 w726_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w726_8 : List Int := [6,-1,-6,-6,1,6,-1,-6,-6,-6,-6,-6]
private theorem k726_8 : ClosedSkeleton12 w726_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w726_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w726_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w726_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w726_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w726_8 28 (by decide +kernel))
private def w726_9 : List Int := [6,-1,6,6,1,6,-1,-6,-6,-6,-6,-6]
private theorem k726_9 : ClosedSkeleton12 w726_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket726 : List (List Int) := [w726_0,w726_1,w726_2,w726_3,w726_4,w726_5,w726_6,w726_7,w726_8,w726_9]
private theorem cov726 : dfaShardWords suffix726 6 = bucket726 := by decide +kernel
theorem close726 (v : List Int) (hv : v ∈ dfaShardWords suffix726 6) : ClosedSkeleton12 v := by
  rw [cov726] at hv
  simp only [bucket726,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k726_0
  · exact hv.symm ▸ k726_1
  · exact hv.symm ▸ k726_2
  · exact hv.symm ▸ k726_3
  · exact hv.symm ▸ k726_4
  · exact hv.symm ▸ k726_5
  · exact hv.symm ▸ k726_6
  · exact hv.symm ▸ k726_7
  · exact hv.symm ▸ k726_8
  · exact hv.symm ▸ k726_9
#print axioms close726
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix727 : List Int := [1,-6,-6,-6,-6,-6]
private def w727_0 : List Int := [6,6,1,1,1,1,1,-6,-6,-6,-6,-6]
private theorem k727_0 : ClosedSkeleton12 w727_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w727_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w727_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w727_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w727_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w727_0 28 gates3 roots3) links3 (by decide +kernel)))
private def w727_1 : List Int := [1,1,6,6,1,1,1,-6,-6,-6,-6,-6]
private theorem k727_1 : ClosedSkeleton12 w727_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w727_2 : List Int := [-6,-1,6,1,-6,1,1,-6,-6,-6,-6,-6]
private theorem k727_2 : ClosedSkeleton12 w727_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w727_3 : List Int := [6,-1,-6,1,6,1,1,-6,-6,-6,-6,-6]
private theorem k727_3 : ClosedSkeleton12 w727_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w727_4 : List Int := [6,-1,6,1,6,1,1,-6,-6,-6,-6,-6]
private theorem k727_4 : ClosedSkeleton12 w727_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w727_5 : List Int := [-1,-1,-1,6,6,1,1,-6,-6,-6,-6,-6]
private theorem k727_5 : ClosedSkeleton12 w727_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w727_6 : List Int := [1,1,1,6,6,1,1,-6,-6,-6,-6,-6]
private theorem k727_6 : ClosedSkeleton12 w727_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w727_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w727_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w727_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w727_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w727_6 28 (by decide +kernel))
private def w727_7 : List Int := [-6,1,-6,-6,-1,-6,1,-6,-6,-6,-6,-6]
private theorem k727_7 : ClosedSkeleton12 w727_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w727_8 : List Int := [-1,-6,-1,6,-1,-6,1,-6,-6,-6,-6,-6]
private theorem k727_8 : ClosedSkeleton12 w727_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w727_9 : List Int := [-6,1,-6,-6,1,-6,1,-6,-6,-6,-6,-6]
private theorem k727_9 : ClosedSkeleton12 w727_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w727_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w727_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w727_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w727_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w727_9 28 (by decide +kernel))
private def w727_10 : List Int := [-1,-6,-1,6,1,-6,1,-6,-6,-6,-6,-6]
private theorem k727_10 : ClosedSkeleton12 w727_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w727_11 : List Int := [-6,-1,-1,-6,-6,-6,1,-6,-6,-6,-6,-6]
private theorem k727_11 : ClosedSkeleton12 w727_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w727_12 : List Int := [1,6,1,6,-1,6,1,-6,-6,-6,-6,-6]
private theorem k727_12 : ClosedSkeleton12 w727_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w727_13 : List Int := [6,1,6,6,-1,6,1,-6,-6,-6,-6,-6]
private theorem k727_13 : ClosedSkeleton12 w727_13 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w727_13 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w727_13 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w727_13 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w727_13 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w727_13 28 (by decide +kernel))
private def w727_14 : List Int := [-1,6,-1,-6,1,6,1,-6,-6,-6,-6,-6]
private theorem k727_14 : ClosedSkeleton12 w727_14 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w727_14 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w727_14 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w727_14 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w727_14 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w727_14 28 (by decide +kernel))
private def w727_15 : List Int := [1,6,-1,6,1,6,1,-6,-6,-6,-6,-6]
private theorem k727_15 : ClosedSkeleton12 w727_15 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w727_16 : List Int := [-6,-1,-1,6,6,6,1,-6,-6,-6,-6,-6]
private theorem k727_16 : ClosedSkeleton12 w727_16 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w727_16 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w727_16 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w727_16 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w727_16 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w727_16 28 (by decide +kernel))
def bucket727 : List (List Int) := [w727_0,w727_1,w727_2,w727_3,w727_4,w727_5,w727_6,w727_7,w727_8,w727_9,w727_10,w727_11,w727_12,w727_13,w727_14,w727_15,w727_16]
private theorem cov727 : dfaShardWords suffix727 6 = bucket727 := by decide +kernel
theorem close727 (v : List Int) (hv : v ∈ dfaShardWords suffix727 6) : ClosedSkeleton12 v := by
  rw [cov727] at hv
  simp only [bucket727,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k727_0
  · exact hv.symm ▸ k727_1
  · exact hv.symm ▸ k727_2
  · exact hv.symm ▸ k727_3
  · exact hv.symm ▸ k727_4
  · exact hv.symm ▸ k727_5
  · exact hv.symm ▸ k727_6
  · exact hv.symm ▸ k727_7
  · exact hv.symm ▸ k727_8
  · exact hv.symm ▸ k727_9
  · exact hv.symm ▸ k727_10
  · exact hv.symm ▸ k727_11
  · exact hv.symm ▸ k727_12
  · exact hv.symm ▸ k727_13
  · exact hv.symm ▸ k727_14
  · exact hv.symm ▸ k727_15
  · exact hv.symm ▸ k727_16
#print axioms close727
end AK3.Cost13.Batch
