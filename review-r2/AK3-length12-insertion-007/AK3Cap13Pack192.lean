import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix772 : List Int := [1,6,1,-6,-1,6]
private def w772_0 : List Int := [6,-1,-1,-1,6,1,1,6,1,-6,-1,6]
private theorem k772_0 : ClosedSkeleton12 w772_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w772_1 : List Int := [6,1,1,1,6,1,1,6,1,-6,-1,6]
private theorem k772_1 : ClosedSkeleton12 w772_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w772_2 : List Int := [-6,-1,-1,6,-1,-6,1,6,1,-6,-1,6]
private theorem k772_2 : ClosedSkeleton12 w772_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w772_3 : List Int := [-6,-1,-1,6,1,-6,1,6,1,-6,-1,6]
private theorem k772_3 : ClosedSkeleton12 w772_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w772_4 : List Int := [6,1,-6,-1,-6,-6,1,6,1,-6,-1,6]
private theorem k772_4 : ClosedSkeleton12 w772_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w772_5 : List Int := [6,6,1,-6,-6,-6,1,6,1,-6,-1,6]
private theorem k772_5 : ClosedSkeleton12 w772_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w772_6 : List Int := [6,-1,-1,-6,-1,6,1,6,1,-6,-1,6]
private theorem k772_6 : ClosedSkeleton12 w772_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w772_7 : List Int := [-6,1,6,-1,6,6,1,6,1,-6,-1,6]
private theorem k772_7 : ClosedSkeleton12 w772_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w772_8 : List Int := [-6,1,6,1,6,6,1,6,1,-6,-1,6]
private theorem k772_8 : ClosedSkeleton12 w772_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w772_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w772_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w772_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w772_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w772_8 28 (by decide +kernel))
private def w772_9 : List Int := [6,6,1,6,6,6,1,6,1,-6,-1,6]
private theorem k772_9 : ClosedSkeleton12 w772_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w772_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w772_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w772_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w772_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w772_9 28 (by decide +kernel))
def bucket772 : List (List Int) := [w772_0,w772_1,w772_2,w772_3,w772_4,w772_5,w772_6,w772_7,w772_8,w772_9]
private theorem cov772 : dfaShardWords suffix772 6 = bucket772 := by decide +kernel
theorem close772 (v : List Int) (hv : v ∈ dfaShardWords suffix772 6) : ClosedSkeleton12 v := by
  rw [cov772] at hv
  simp only [bucket772,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k772_0
  · exact hv.symm ▸ k772_1
  · exact hv.symm ▸ k772_2
  · exact hv.symm ▸ k772_3
  · exact hv.symm ▸ k772_4
  · exact hv.symm ▸ k772_5
  · exact hv.symm ▸ k772_6
  · exact hv.symm ▸ k772_7
  · exact hv.symm ▸ k772_8
  · exact hv.symm ▸ k772_9
#print axioms close772
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix773 : List Int := [6,6,1,-6,-1,6]
private def w773_0 : List Int := [1,1,6,-1,-1,-1,6,6,1,-6,-1,6]
private theorem k773_0 : ClosedSkeleton12 w773_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w773_1 : List Int := [1,6,-1,-6,-1,-1,6,6,1,-6,-1,6]
private theorem k773_1 : ClosedSkeleton12 w773_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w773_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w773_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w773_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w773_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w773_1 28 (by decide +kernel))
private def w773_2 : List Int := [-1,-6,-6,1,-6,-1,6,6,1,-6,-1,6]
private theorem k773_2 : ClosedSkeleton12 w773_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w773_3 : List Int := [-1,-6,-6,1,6,-1,6,6,1,-6,-1,6]
private theorem k773_3 : ClosedSkeleton12 w773_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w773_4 : List Int := [1,1,6,1,1,1,6,6,1,-6,-1,6]
private theorem k773_4 : ClosedSkeleton12 w773_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w773_5 : List Int := [-1,6,1,-6,1,1,6,6,1,-6,-1,6]
private theorem k773_5 : ClosedSkeleton12 w773_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w773_6 : List Int := [-1,6,1,6,1,1,6,6,1,-6,-1,6]
private theorem k773_6 : ClosedSkeleton12 w773_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w773_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w773_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w773_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w773_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w773_6 28 (by decide +kernel))
private def w773_7 : List Int := [1,-6,-6,-1,-6,1,6,6,1,-6,-1,6]
private theorem k773_7 : ClosedSkeleton12 w773_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w773_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w773_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w773_7 16 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (rejects_sound w773_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w773_7 28 (by decide +kernel))
private def w773_8 : List Int := [1,-6,-6,-6,1,6,6,6,1,-6,-1,6]
private theorem k773_8 : ClosedSkeleton12 w773_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w773_9 : List Int := [1,6,6,6,1,6,6,6,1,-6,-1,6]
private theorem k773_9 : ClosedSkeleton12 w773_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w773_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w773_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w773_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w773_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w773_9 28 (by decide +kernel))
def bucket773 : List (List Int) := [w773_0,w773_1,w773_2,w773_3,w773_4,w773_5,w773_6,w773_7,w773_8,w773_9]
private theorem cov773 : dfaShardWords suffix773 6 = bucket773 := by decide +kernel
theorem close773 (v : List Int) (hv : v ∈ dfaShardWords suffix773 6) : ClosedSkeleton12 v := by
  rw [cov773] at hv
  simp only [bucket773,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k773_0
  · exact hv.symm ▸ k773_1
  · exact hv.symm ▸ k773_2
  · exact hv.symm ▸ k773_3
  · exact hv.symm ▸ k773_4
  · exact hv.symm ▸ k773_5
  · exact hv.symm ▸ k773_6
  · exact hv.symm ▸ k773_7
  · exact hv.symm ▸ k773_8
  · exact hv.symm ▸ k773_9
#print axioms close773
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix774 : List Int := [-1,-1,-6,-6,-1,6]
private def w774_0 : List Int := [-6,-6,-1,-1,-1,-1,-1,-1,-6,-6,-1,6]
private theorem k774_0 : ClosedSkeleton12 w774_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w774_1 : List Int := [-1,-6,-1,-1,-6,-1,-1,-1,-6,-6,-1,6]
private theorem k774_1 : ClosedSkeleton12 w774_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w774_2 : List Int := [-1,-1,-1,-6,-6,-1,-1,-1,-6,-6,-1,6]
private theorem k774_2 : ClosedSkeleton12 w774_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w774_3 : List Int := [1,1,1,-6,-6,-1,-1,-1,-6,-6,-1,6]
private theorem k774_3 : ClosedSkeleton12 w774_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w774_4 : List Int := [-6,-1,6,1,6,-1,-1,-1,-6,-6,-1,6]
private theorem k774_4 : ClosedSkeleton12 w774_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w774_5 : List Int := [6,-1,-1,-1,-1,-6,-1,-1,-6,-6,-1,6]
private theorem k774_5 : ClosedSkeleton12 w774_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w774_6 : List Int := [-1,-6,1,-6,-1,-6,-1,-1,-6,-6,-1,6]
private theorem k774_6 : ClosedSkeleton12 w774_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w774_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w774_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w774_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w774_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w774_6 28 (by decide +kernel))
private def w774_7 : List Int := [1,6,1,-6,1,-6,-1,-1,-6,-6,-1,6]
private theorem k774_7 : ClosedSkeleton12 w774_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w774_8 : List Int := [-6,-6,1,1,-6,-6,-1,-1,-6,-6,-1,6]
private theorem k774_8 : ClosedSkeleton12 w774_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w774_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w774_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w774_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w774_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w774_8 28 (by decide +kernel))
private def w774_9 : List Int := [6,1,1,-6,-6,-6,-1,-1,-6,-6,-1,6]
private theorem k774_9 : ClosedSkeleton12 w774_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w774_10 : List Int := [6,-1,-1,-1,-1,6,-1,-1,-6,-6,-1,6]
private theorem k774_10 : ClosedSkeleton12 w774_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w774_11 : List Int := [-1,-6,1,-6,-1,6,-1,-1,-6,-6,-1,6]
private theorem k774_11 : ClosedSkeleton12 w774_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w774_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w774_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w774_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w774_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w774_11 28 (by decide +kernel))
private def w774_12 : List Int := [1,6,1,-6,1,6,-1,-1,-6,-6,-1,6]
private theorem k774_12 : ClosedSkeleton12 w774_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w774_13 : List Int := [-6,-6,1,1,6,6,-1,-1,-6,-6,-1,6]
private theorem k774_13 : ClosedSkeleton12 w774_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w774_14 : List Int := [6,1,1,6,6,6,-1,-1,-6,-6,-1,6]
private theorem k774_14 : ClosedSkeleton12 w774_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket774 : List (List Int) := [w774_0,w774_1,w774_2,w774_3,w774_4,w774_5,w774_6,w774_7,w774_8,w774_9,w774_10,w774_11,w774_12,w774_13,w774_14]
private theorem cov774 : dfaShardWords suffix774 6 = bucket774 := by decide +kernel
theorem close774 (v : List Int) (hv : v ∈ dfaShardWords suffix774 6) : ClosedSkeleton12 v := by
  rw [cov774] at hv
  simp only [bucket774,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k774_0
  · exact hv.symm ▸ k774_1
  · exact hv.symm ▸ k774_2
  · exact hv.symm ▸ k774_3
  · exact hv.symm ▸ k774_4
  · exact hv.symm ▸ k774_5
  · exact hv.symm ▸ k774_6
  · exact hv.symm ▸ k774_7
  · exact hv.symm ▸ k774_8
  · exact hv.symm ▸ k774_9
  · exact hv.symm ▸ k774_10
  · exact hv.symm ▸ k774_11
  · exact hv.symm ▸ k774_12
  · exact hv.symm ▸ k774_13
  · exact hv.symm ▸ k774_14
#print axioms close774
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix775 : List Int := [-6,-1,-6,-6,-1,6]
private def w775_0 : List Int := [6,1,6,-1,-1,-1,-6,-1,-6,-6,-1,6]
private theorem k775_0 : ClosedSkeleton12 w775_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w775_1 : List Int := [-1,6,-1,-6,-6,-1,-6,-1,-6,-6,-1,6]
private theorem k775_1 : ClosedSkeleton12 w775_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w775_2 : List Int := [1,1,6,-1,6,-1,-6,-1,-6,-6,-1,6]
private theorem k775_2 : ClosedSkeleton12 w775_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w775_3 : List Int := [1,6,1,1,1,1,-6,-1,-6,-6,-1,6]
private theorem k775_3 : ClosedSkeleton12 w775_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w775_4 : List Int := [6,1,6,1,1,1,-6,-1,-6,-6,-1,6]
private theorem k775_4 : ClosedSkeleton12 w775_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w775_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w775_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w775_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w775_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w775_4 28 (by decide +kernel))
private def w775_5 : List Int := [-1,-1,-6,-1,-6,1,-6,-1,-6,-6,-1,6]
private theorem k775_5 : ClosedSkeleton12 w775_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w775_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w775_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w775_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w775_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w775_5 28 (by decide +kernel))
private def w775_6 : List Int := [-1,-1,-6,1,-6,1,-6,-1,-6,-6,-1,6]
private theorem k775_6 : ClosedSkeleton12 w775_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w775_7 : List Int := [-6,-6,-6,1,6,1,-6,-1,-6,-6,-1,6]
private theorem k775_7 : ClosedSkeleton12 w775_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w775_8 : List Int := [6,6,6,1,6,1,-6,-1,-6,-6,-1,6]
private theorem k775_8 : ClosedSkeleton12 w775_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w775_9 : List Int := [1,-6,-1,6,6,1,-6,-1,-6,-6,-1,6]
private theorem k775_9 : ClosedSkeleton12 w775_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w775_10 : List Int := [1,-6,1,6,6,1,-6,-1,-6,-6,-1,6]
private theorem k775_10 : ClosedSkeleton12 w775_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w775_11 : List Int := [-6,-1,-1,-6,1,-6,-6,-1,-6,-6,-1,6]
private theorem k775_11 : ClosedSkeleton12 w775_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w775_12 : List Int := [6,-1,-6,-1,-6,-6,-6,-1,-6,-6,-1,6]
private theorem k775_12 : ClosedSkeleton12 w775_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w775_13 : List Int := [6,-1,6,-1,-6,-6,-6,-1,-6,-6,-1,6]
private theorem k775_13 : ClosedSkeleton12 w775_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket775 : List (List Int) := [w775_0,w775_1,w775_2,w775_3,w775_4,w775_5,w775_6,w775_7,w775_8,w775_9,w775_10,w775_11,w775_12,w775_13]
private theorem cov775 : dfaShardWords suffix775 6 = bucket775 := by decide +kernel
theorem close775 (v : List Int) (hv : v ∈ dfaShardWords suffix775 6) : ClosedSkeleton12 v := by
  rw [cov775] at hv
  simp only [bucket775,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k775_0
  · exact hv.symm ▸ k775_1
  · exact hv.symm ▸ k775_2
  · exact hv.symm ▸ k775_3
  · exact hv.symm ▸ k775_4
  · exact hv.symm ▸ k775_5
  · exact hv.symm ▸ k775_6
  · exact hv.symm ▸ k775_7
  · exact hv.symm ▸ k775_8
  · exact hv.symm ▸ k775_9
  · exact hv.symm ▸ k775_10
  · exact hv.symm ▸ k775_11
  · exact hv.symm ▸ k775_12
  · exact hv.symm ▸ k775_13
#print axioms close775
end AK3.Cost13.Batch
