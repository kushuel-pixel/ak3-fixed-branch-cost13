import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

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
