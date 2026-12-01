import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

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
