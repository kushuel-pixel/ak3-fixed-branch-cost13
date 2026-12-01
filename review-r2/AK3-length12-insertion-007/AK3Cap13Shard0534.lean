import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix534 : List Int := [1,1,-6,-6,-1,-6]
private def w534_0 : List Int := [-6,1,1,-6,1,1,1,1,-6,-6,-1,-6]
private theorem k534_0 : ClosedSkeleton12 w534_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w534_1 : List Int := [1,1,-6,-6,1,1,1,1,-6,-6,-1,-6]
private theorem k534_1 : ClosedSkeleton12 w534_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w534_2 : List Int := [-1,6,-1,-1,-6,1,1,1,-6,-6,-1,-6]
private theorem k534_2 : ClosedSkeleton12 w534_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w534_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w534_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w534_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w534_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w534_2 28 (by decide +kernel))
private def w534_3 : List Int := [-6,-1,-6,1,-6,1,1,1,-6,-6,-1,-6]
private theorem k534_3 : ClosedSkeleton12 w534_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w534_4 : List Int := [-1,6,-1,-1,6,1,1,1,-6,-6,-1,-6]
private theorem k534_4 : ClosedSkeleton12 w534_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w534_5 : List Int := [-6,-1,-6,1,6,1,1,1,-6,-6,-1,-6]
private theorem k534_5 : ClosedSkeleton12 w534_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w534_6 : List Int := [1,-6,-1,-6,-1,-6,1,1,-6,-6,-1,-6]
private theorem k534_6 : ClosedSkeleton12 w534_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w534_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w534_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w534_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w534_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w534_6 28 (by decide +kernel))
private def w534_7 : List Int := [1,-6,1,-6,-1,-6,1,1,-6,-6,-1,-6]
private theorem k534_7 : ClosedSkeleton12 w534_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w534_8 : List Int := [-1,-1,6,1,1,-6,1,1,-6,-6,-1,-6]
private theorem k534_8 : ClosedSkeleton12 w534_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w534_9 : List Int := [6,1,-6,-6,1,-6,1,1,-6,-6,-1,-6]
private theorem k534_9 : ClosedSkeleton12 w534_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w534_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w534_9 10 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (rejects_sound w534_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w534_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w534_9 28 (by decide +kernel))
private def w534_10 : List Int := [-1,-6,-1,-6,-1,6,1,1,-6,-6,-1,-6]
private theorem k534_10 : ClosedSkeleton12 w534_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w534_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w534_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w534_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w534_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w534_10 28 (by decide +kernel))
private def w534_11 : List Int := [-6,1,6,6,-1,6,1,1,-6,-6,-1,-6]
private theorem k534_11 : ClosedSkeleton12 w534_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w534_12 : List Int := [1,6,1,6,1,6,1,1,-6,-6,-1,-6]
private theorem k534_12 : ClosedSkeleton12 w534_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w534_13 : List Int := [6,1,6,6,1,6,1,1,-6,-6,-1,-6]
private theorem k534_13 : ClosedSkeleton12 w534_13 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w534_13 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w534_13 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w534_13 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w534_13 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w534_13 28 (by decide +kernel))
private def w534_14 : List Int := [1,-6,-6,-1,6,6,1,1,-6,-6,-1,-6]
private theorem k534_14 : ClosedSkeleton12 w534_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket534 : List (List Int) := [w534_0,w534_1,w534_2,w534_3,w534_4,w534_5,w534_6,w534_7,w534_8,w534_9,w534_10,w534_11,w534_12,w534_13,w534_14]
private theorem cov534 : dfaShardWords suffix534 6 = bucket534 := by decide +kernel
theorem close534 (v : List Int) (hv : v ∈ dfaShardWords suffix534 6) : ClosedSkeleton12 v := by
  rw [cov534] at hv
  simp only [bucket534,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k534_0
  · exact hv.symm ▸ k534_1
  · exact hv.symm ▸ k534_2
  · exact hv.symm ▸ k534_3
  · exact hv.symm ▸ k534_4
  · exact hv.symm ▸ k534_5
  · exact hv.symm ▸ k534_6
  · exact hv.symm ▸ k534_7
  · exact hv.symm ▸ k534_8
  · exact hv.symm ▸ k534_9
  · exact hv.symm ▸ k534_10
  · exact hv.symm ▸ k534_11
  · exact hv.symm ▸ k534_12
  · exact hv.symm ▸ k534_13
  · exact hv.symm ▸ k534_14
#print axioms close534
end AK3.Cost13.Batch
