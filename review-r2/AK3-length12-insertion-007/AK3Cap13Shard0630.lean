import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix630 : List Int := [1,1,1,6,1,-6]
private def w630_0 : List Int := [-1,-6,-1,-6,1,1,1,1,1,6,1,-6]
private theorem k630_0 : ClosedSkeleton12 w630_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w630_1 : List Int := [-6,1,6,6,1,1,1,1,1,6,1,-6]
private theorem k630_1 : ClosedSkeleton12 w630_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w630_2 : List Int := [-6,-6,-1,-1,-6,1,1,1,1,6,1,-6]
private theorem k630_2 : ClosedSkeleton12 w630_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w630_3 : List Int := [1,-6,-6,1,6,1,1,1,1,6,1,-6]
private theorem k630_3 : ClosedSkeleton12 w630_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w630_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w630_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w630_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w630_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w630_3 28 (by decide +kernel))
private def w630_4 : List Int := [6,-1,-1,6,6,1,1,1,1,6,1,-6]
private theorem k630_4 : ClosedSkeleton12 w630_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w630_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w630_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w630_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w630_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w630_4 28 (by decide +kernel))
private def w630_5 : List Int := [6,6,-1,-6,-1,-6,1,1,1,6,1,-6]
private theorem k630_5 : ClosedSkeleton12 w630_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w630_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w630_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w630_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w630_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w630_5 28 (by decide +kernel))
private def w630_6 : List Int := [-6,-1,-6,1,1,-6,1,1,1,6,1,-6]
private theorem k630_6 : ClosedSkeleton12 w630_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w630_7 : List Int := [-1,-1,6,-1,-6,-6,1,1,1,6,1,-6]
private theorem k630_7 : ClosedSkeleton12 w630_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w630_8 : List Int := [6,1,6,-1,-1,6,1,1,1,6,1,-6]
private theorem k630_8 : ClosedSkeleton12 w630_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w630_9 : List Int := [-6,-6,1,6,1,6,1,1,1,6,1,-6]
private theorem k630_9 : ClosedSkeleton12 w630_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w630_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w630_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w630_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w630_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w630_9 28 (by decide +kernel))
private def w630_10 : List Int := [1,1,6,-1,6,6,1,1,1,6,1,-6]
private theorem k630_10 : ClosedSkeleton12 w630_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w630_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w630_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w630_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w630_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w630_10 28 (by decide +kernel))
def bucket630 : List (List Int) := [w630_0,w630_1,w630_2,w630_3,w630_4,w630_5,w630_6,w630_7,w630_8,w630_9,w630_10]
private theorem cov630 : dfaShardWords suffix630 6 = bucket630 := by decide +kernel
theorem close630 (v : List Int) (hv : v ∈ dfaShardWords suffix630 6) : ClosedSkeleton12 v := by
  rw [cov630] at hv
  simp only [bucket630,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k630_0
  · exact hv.symm ▸ k630_1
  · exact hv.symm ▸ k630_2
  · exact hv.symm ▸ k630_3
  · exact hv.symm ▸ k630_4
  · exact hv.symm ▸ k630_5
  · exact hv.symm ▸ k630_6
  · exact hv.symm ▸ k630_7
  · exact hv.symm ▸ k630_8
  · exact hv.symm ▸ k630_9
  · exact hv.symm ▸ k630_10
#print axioms close630
end AK3.Cost13.Batch
