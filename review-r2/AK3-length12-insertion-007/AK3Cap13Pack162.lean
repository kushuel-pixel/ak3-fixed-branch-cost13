import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix651 : List Int := [-1,-6,-1,-1,-6,-6]
private def w651_0 : List Int := [-6,-1,-1,6,-1,-1,-1,-6,-1,-1,-6,-6]
private theorem k651_0 : ClosedSkeleton12 w651_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w651_1 : List Int := [6,1,-6,-1,-6,-1,-1,-6,-1,-1,-6,-6]
private theorem k651_1 : ClosedSkeleton12 w651_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w651_2 : List Int := [6,6,1,-6,-6,-1,-1,-6,-1,-1,-6,-6]
private theorem k651_2 : ClosedSkeleton12 w651_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w651_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w651_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w651_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w651_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w651_2 28 (by decide +kernel))
private def w651_3 : List Int := [-1,-6,1,1,6,-1,-1,-6,-1,-1,-6,-6]
private theorem k651_3 : ClosedSkeleton12 w651_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w651_4 : List Int := [1,6,1,6,-1,-6,-1,-6,-1,-1,-6,-6]
private theorem k651_4 : ClosedSkeleton12 w651_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w651_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w651_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w651_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w651_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w651_4 28 (by decide +kernel))
private def w651_5 : List Int := [6,1,6,6,-1,-6,-1,-6,-1,-1,-6,-6]
private theorem k651_5 : ClosedSkeleton12 w651_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w651_6 : List Int := [-1,6,-1,-6,1,-6,-1,-6,-1,-1,-6,-6]
private theorem k651_6 : ClosedSkeleton12 w651_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w651_7 : List Int := [1,6,-1,6,1,-6,-1,-6,-1,-1,-6,-6]
private theorem k651_7 : ClosedSkeleton12 w651_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w651_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w651_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w651_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w651_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w651_7 28 (by decide +kernel))
private def w651_8 : List Int := [6,6,-1,-1,-6,-6,-1,-6,-1,-1,-6,-6]
private theorem k651_8 : ClosedSkeleton12 w651_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w651_9 : List Int := [-1,6,6,-1,-6,-6,-1,-6,-1,-1,-6,-6]
private theorem k651_9 : ClosedSkeleton12 w651_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w651_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w651_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w651_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w651_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w651_9 28 (by decide +kernel))
private def w651_10 : List Int := [-6,1,1,1,1,6,-1,-6,-1,-1,-6,-6]
private theorem k651_10 : ClosedSkeleton12 w651_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w651_11 : List Int := [1,1,-6,1,1,6,-1,-6,-1,-1,-6,-6]
private theorem k651_11 : ClosedSkeleton12 w651_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket651 : List (List Int) := [w651_0,w651_1,w651_2,w651_3,w651_4,w651_5,w651_6,w651_7,w651_8,w651_9,w651_10,w651_11]
private theorem cov651 : dfaShardWords suffix651 6 = bucket651 := by decide +kernel
theorem close651 (v : List Int) (hv : v ∈ dfaShardWords suffix651 6) : ClosedSkeleton12 v := by
  rw [cov651] at hv
  simp only [bucket651,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k651_0
  · exact hv.symm ▸ k651_1
  · exact hv.symm ▸ k651_2
  · exact hv.symm ▸ k651_3
  · exact hv.symm ▸ k651_4
  · exact hv.symm ▸ k651_5
  · exact hv.symm ▸ k651_6
  · exact hv.symm ▸ k651_7
  · exact hv.symm ▸ k651_8
  · exact hv.symm ▸ k651_9
  · exact hv.symm ▸ k651_10
  · exact hv.symm ▸ k651_11
#print axioms close651
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix652 : List Int := [1,-6,-1,-1,-6,-6]
private def w652_0 : List Int := [-6,-1,-1,6,1,1,1,-6,-1,-1,-6,-6]
private theorem k652_0 : ClosedSkeleton12 w652_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w652_1 : List Int := [6,1,-6,-1,-6,1,1,-6,-1,-1,-6,-6]
private theorem k652_1 : ClosedSkeleton12 w652_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w652_2 : List Int := [6,6,1,-6,-6,1,1,-6,-1,-1,-6,-6]
private theorem k652_2 : ClosedSkeleton12 w652_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w652_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w652_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w652_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w652_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w652_2 28 (by decide +kernel))
private def w652_3 : List Int := [-1,-6,1,1,6,1,1,-6,-1,-1,-6,-6]
private theorem k652_3 : ClosedSkeleton12 w652_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w652_4 : List Int := [1,6,1,6,-1,-6,1,-6,-1,-1,-6,-6]
private theorem k652_4 : ClosedSkeleton12 w652_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w652_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w652_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w652_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w652_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w652_4 28 (by decide +kernel))
private def w652_5 : List Int := [6,1,6,6,-1,-6,1,-6,-1,-1,-6,-6]
private theorem k652_5 : ClosedSkeleton12 w652_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w652_6 : List Int := [-1,6,-1,-6,1,-6,1,-6,-1,-1,-6,-6]
private theorem k652_6 : ClosedSkeleton12 w652_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w652_7 : List Int := [1,6,-1,6,1,-6,1,-6,-1,-1,-6,-6]
private theorem k652_7 : ClosedSkeleton12 w652_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w652_8 : List Int := [6,6,-1,-1,-6,-6,1,-6,-1,-1,-6,-6]
private theorem k652_8 : ClosedSkeleton12 w652_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w652_9 : List Int := [-1,6,6,-1,-6,-6,1,-6,-1,-1,-6,-6]
private theorem k652_9 : ClosedSkeleton12 w652_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w652_10 : List Int := [-6,1,1,1,1,6,1,-6,-1,-1,-6,-6]
private theorem k652_10 : ClosedSkeleton12 w652_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w652_11 : List Int := [1,1,-6,1,1,6,1,-6,-1,-1,-6,-6]
private theorem k652_11 : ClosedSkeleton12 w652_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w652_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w652_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w652_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w652_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w652_11 28 (by decide +kernel))
def bucket652 : List (List Int) := [w652_0,w652_1,w652_2,w652_3,w652_4,w652_5,w652_6,w652_7,w652_8,w652_9,w652_10,w652_11]
private theorem cov652 : dfaShardWords suffix652 6 = bucket652 := by decide +kernel
theorem close652 (v : List Int) (hv : v ∈ dfaShardWords suffix652 6) : ClosedSkeleton12 v := by
  rw [cov652] at hv
  simp only [bucket652,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k652_0
  · exact hv.symm ▸ k652_1
  · exact hv.symm ▸ k652_2
  · exact hv.symm ▸ k652_3
  · exact hv.symm ▸ k652_4
  · exact hv.symm ▸ k652_5
  · exact hv.symm ▸ k652_6
  · exact hv.symm ▸ k652_7
  · exact hv.symm ▸ k652_8
  · exact hv.symm ▸ k652_9
  · exact hv.symm ▸ k652_10
  · exact hv.symm ▸ k652_11
#print axioms close652
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix653 : List Int := [-6,-6,-1,-1,-6,-6]
private def w653_0 : List Int := [-6,1,-6,-1,-1,-1,-6,-6,-1,-1,-6,-6]
private theorem k653_0 : ClosedSkeleton12 w653_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w653_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w653_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w653_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w653_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w653_0 28 (by decide +kernel))
private def w653_1 : List Int := [1,6,1,-6,-6,-1,-6,-6,-1,-1,-6,-6]
private theorem k653_1 : ClosedSkeleton12 w653_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w653_2 : List Int := [-1,-1,6,1,6,-1,-6,-6,-1,-1,-6,-6]
private theorem k653_2 : ClosedSkeleton12 w653_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w653_2 4 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w653_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w653_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w653_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w653_2 28 (by decide +kernel))
private def w653_3 : List Int := [-6,1,-6,1,1,1,-6,-6,-1,-1,-6,-6]
private theorem k653_3 : ClosedSkeleton12 w653_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w653_4 : List Int := [-6,-6,1,-6,1,1,-6,-6,-1,-1,-6,-6]
private theorem k653_4 : ClosedSkeleton12 w653_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w653_5 : List Int := [1,1,6,-1,-6,1,-6,-6,-1,-1,-6,-6]
private theorem k653_5 : ClosedSkeleton12 w653_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w653_6 : List Int := [1,6,-1,-6,-6,1,-6,-6,-1,-1,-6,-6]
private theorem k653_6 : ClosedSkeleton12 w653_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w653_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w653_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w653_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w653_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w653_6 28 (by decide +kernel))
private def w653_7 : List Int := [-1,-1,6,-1,6,1,-6,-6,-1,-1,-6,-6]
private theorem k653_7 : ClosedSkeleton12 w653_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w653_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w653_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w653_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w653_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w653_7 28 (by decide +kernel))
private def w653_8 : List Int := [-1,6,-1,6,6,1,-6,-6,-1,-1,-6,-6]
private theorem k653_8 : ClosedSkeleton12 w653_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w653_9 : List Int := [1,1,6,6,-1,-6,-6,-6,-1,-1,-6,-6]
private theorem k653_9 : ClosedSkeleton12 w653_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w653_10 : List Int := [-1,6,6,1,1,-6,-6,-6,-1,-1,-6,-6]
private theorem k653_10 : ClosedSkeleton12 w653_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w653_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w653_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w653_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w653_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w653_10 28 (by decide +kernel))
private def w653_11 : List Int := [-6,-6,-6,-6,1,-6,-6,-6,-1,-1,-6,-6]
private theorem k653_11 : ClosedSkeleton12 w653_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w653_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w653_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w653_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w653_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w653_11 28 (by decide +kernel))
private def w653_12 : List Int := [-6,1,6,-1,-6,-6,-6,-6,-1,-1,-6,-6]
private theorem k653_12 : ClosedSkeleton12 w653_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w653_13 : List Int := [-6,1,6,1,-6,-6,-6,-6,-1,-1,-6,-6]
private theorem k653_13 : ClosedSkeleton12 w653_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket653 : List (List Int) := [w653_0,w653_1,w653_2,w653_3,w653_4,w653_5,w653_6,w653_7,w653_8,w653_9,w653_10,w653_11,w653_12,w653_13]
private theorem cov653 : dfaShardWords suffix653 6 = bucket653 := by decide +kernel
theorem close653 (v : List Int) (hv : v ∈ dfaShardWords suffix653 6) : ClosedSkeleton12 v := by
  rw [cov653] at hv
  simp only [bucket653,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k653_0
  · exact hv.symm ▸ k653_1
  · exact hv.symm ▸ k653_2
  · exact hv.symm ▸ k653_3
  · exact hv.symm ▸ k653_4
  · exact hv.symm ▸ k653_5
  · exact hv.symm ▸ k653_6
  · exact hv.symm ▸ k653_7
  · exact hv.symm ▸ k653_8
  · exact hv.symm ▸ k653_9
  · exact hv.symm ▸ k653_10
  · exact hv.symm ▸ k653_11
  · exact hv.symm ▸ k653_12
  · exact hv.symm ▸ k653_13
#print axioms close653
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix654 : List Int := [-1,6,-1,-1,-6,-6]
private def w654_0 : List Int := [-6,-1,-1,-6,-1,-1,-1,6,-1,-1,-6,-6]
private theorem k654_0 : ClosedSkeleton12 w654_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w654_1 : List Int := [-6,-1,-6,-1,-6,-1,-1,6,-1,-1,-6,-6]
private theorem k654_1 : ClosedSkeleton12 w654_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w654_2 : List Int := [-1,6,1,1,-6,-1,-1,6,-1,-1,-6,-6]
private theorem k654_2 : ClosedSkeleton12 w654_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w654_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w654_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w654_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w654_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w654_2 28 (by decide +kernel))
private def w654_3 : List Int := [1,6,1,1,6,-1,-1,6,-1,-1,-6,-6]
private theorem k654_3 : ClosedSkeleton12 w654_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w654_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w654_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w654_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w654_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w654_3 28 (by decide +kernel))
private def w654_4 : List Int := [6,1,6,1,6,-1,-1,6,-1,-1,-6,-6]
private theorem k654_4 : ClosedSkeleton12 w654_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w654_5 : List Int := [6,-1,-6,-6,-1,-6,-1,6,-1,-1,-6,-6]
private theorem k654_5 : ClosedSkeleton12 w654_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w654_6 : List Int := [6,-1,6,6,-1,-6,-1,6,-1,-1,-6,-6]
private theorem k654_6 : ClosedSkeleton12 w654_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w654_7 : List Int := [6,1,1,1,1,-6,-1,6,-1,-1,-6,-6]
private theorem k654_7 : ClosedSkeleton12 w654_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w654_8 : List Int := [-1,-6,1,-6,1,-6,-1,6,-1,-1,-6,-6]
private theorem k654_8 : ClosedSkeleton12 w654_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w654_9 : List Int := [1,-6,-6,1,-6,-6,-1,6,-1,-1,-6,-6]
private theorem k654_9 : ClosedSkeleton12 w654_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w654_10 : List Int := [-1,-1,6,-1,-1,6,-1,6,-1,-1,-6,-6]
private theorem k654_10 : ClosedSkeleton12 w654_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w654_11 : List Int := [-1,6,-1,6,-1,6,-1,6,-1,-1,-6,-6]
private theorem k654_11 : ClosedSkeleton12 w654_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w654_12 : List Int := [1,-6,-1,-6,1,6,-1,6,-1,-1,-6,-6]
private theorem k654_12 : ClosedSkeleton12 w654_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w654_13 : List Int := [1,-6,1,-6,1,6,-1,6,-1,-1,-6,-6]
private theorem k654_13 : ClosedSkeleton12 w654_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w654_14 : List Int := [-6,-6,-1,-1,6,6,-1,6,-1,-1,-6,-6]
private theorem k654_14 : ClosedSkeleton12 w654_14 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w654_14 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w654_14 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w654_14 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w654_14 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w654_14 28 (by decide +kernel))
def bucket654 : List (List Int) := [w654_0,w654_1,w654_2,w654_3,w654_4,w654_5,w654_6,w654_7,w654_8,w654_9,w654_10,w654_11,w654_12,w654_13,w654_14]
private theorem cov654 : dfaShardWords suffix654 6 = bucket654 := by decide +kernel
theorem close654 (v : List Int) (hv : v ∈ dfaShardWords suffix654 6) : ClosedSkeleton12 v := by
  rw [cov654] at hv
  simp only [bucket654,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k654_0
  · exact hv.symm ▸ k654_1
  · exact hv.symm ▸ k654_2
  · exact hv.symm ▸ k654_3
  · exact hv.symm ▸ k654_4
  · exact hv.symm ▸ k654_5
  · exact hv.symm ▸ k654_6
  · exact hv.symm ▸ k654_7
  · exact hv.symm ▸ k654_8
  · exact hv.symm ▸ k654_9
  · exact hv.symm ▸ k654_10
  · exact hv.symm ▸ k654_11
  · exact hv.symm ▸ k654_12
  · exact hv.symm ▸ k654_13
  · exact hv.symm ▸ k654_14
#print axioms close654
end AK3.Cost13.Batch
