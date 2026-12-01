import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix126 : List Int := [-1,-1,6,1,-6,-1]
private def w126_0 : List Int := [6,6,6,6,-1,-1,-1,-1,6,1,-6,-1]
private theorem k126_0 : ClosedSkeleton12 w126_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w126_1 : List Int := [-6,-6,-1,-6,-6,-1,-1,-1,6,1,-6,-1]
private theorem k126_1 : ClosedSkeleton12 w126_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w126_2 : List Int := [-6,-6,-1,6,6,-1,-1,-1,6,1,-6,-1]
private theorem k126_2 : ClosedSkeleton12 w126_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w126_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w126_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w126_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w126_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w126_2 28 (by decide +kernel))
private def w126_3 : List Int := [-1,-1,6,-1,-1,-6,-1,-1,6,1,-6,-1]
private theorem k126_3 : ClosedSkeleton12 w126_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w126_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w126_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w126_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w126_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w126_3 28 (by decide +kernel))
private def w126_4 : List Int := [-1,6,-1,6,-1,-6,-1,-1,6,1,-6,-1]
private theorem k126_4 : ClosedSkeleton12 w126_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w126_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w126_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w126_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w126_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w126_4 28 (by decide +kernel))
private def w126_5 : List Int := [1,-6,-1,-6,1,-6,-1,-1,6,1,-6,-1]
private theorem k126_5 : ClosedSkeleton12 w126_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w126_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w126_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w126_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w126_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w126_5 28 (by decide +kernel))
private def w126_6 : List Int := [1,-6,1,-6,1,-6,-1,-1,6,1,-6,-1]
private theorem k126_6 : ClosedSkeleton12 w126_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w126_7 : List Int := [6,-1,-1,-6,-6,-6,-1,-1,6,1,-6,-1]
private theorem k126_7 : ClosedSkeleton12 w126_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w126_8 : List Int := [-1,6,-1,-6,-1,6,-1,-1,6,1,-6,-1]
private theorem k126_8 : ClosedSkeleton12 w126_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w126_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w126_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w126_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w126_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w126_8 28 (by decide +kernel))
private def w126_9 : List Int := [1,6,-1,6,-1,6,-1,-1,6,1,-6,-1]
private theorem k126_9 : ClosedSkeleton12 w126_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w126_10 : List Int := [-1,-6,-1,-6,1,6,-1,-1,6,1,-6,-1]
private theorem k126_10 : ClosedSkeleton12 w126_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w126_11 : List Int := [-6,1,6,6,1,6,-1,-1,6,1,-6,-1]
private theorem k126_11 : ClosedSkeleton12 w126_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w126_12 : List Int := [1,-6,-6,1,6,6,-1,-1,6,1,-6,-1]
private theorem k126_12 : ClosedSkeleton12 w126_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w126_13 : List Int := [6,-1,-1,6,6,6,-1,-1,6,1,-6,-1]
private theorem k126_13 : ClosedSkeleton12 w126_13 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w126_13 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w126_13 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w126_13 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w126_13 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w126_13 28 (by decide +kernel))
def bucket126 : List (List Int) := [w126_0,w126_1,w126_2,w126_3,w126_4,w126_5,w126_6,w126_7,w126_8,w126_9,w126_10,w126_11,w126_12,w126_13]
private theorem cov126 : dfaShardWords suffix126 6 = bucket126 := by decide +kernel
theorem close126 (v : List Int) (hv : v ∈ dfaShardWords suffix126 6) : ClosedSkeleton12 v := by
  rw [cov126] at hv
  simp only [bucket126,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k126_0
  · exact hv.symm ▸ k126_1
  · exact hv.symm ▸ k126_2
  · exact hv.symm ▸ k126_3
  · exact hv.symm ▸ k126_4
  · exact hv.symm ▸ k126_5
  · exact hv.symm ▸ k126_6
  · exact hv.symm ▸ k126_7
  · exact hv.symm ▸ k126_8
  · exact hv.symm ▸ k126_9
  · exact hv.symm ▸ k126_10
  · exact hv.symm ▸ k126_11
  · exact hv.symm ▸ k126_12
  · exact hv.symm ▸ k126_13
#print axioms close126
end AK3.Cost13.Batch
