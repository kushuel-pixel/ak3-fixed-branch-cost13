import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix277 : List Int := [1,6,-1,-6,1,1]
private def w277_0 : List Int := [1,6,1,6,1,1,1,6,-1,-6,1,1]
private theorem k277_0 : ClosedSkeleton12 w277_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w277_1 : List Int := [6,1,6,6,1,1,1,6,-1,-6,1,1]
private theorem k277_1 : ClosedSkeleton12 w277_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w277_2 : List Int := [-1,-6,-6,-1,-6,1,1,6,-1,-6,1,1]
private theorem k277_2 : ClosedSkeleton12 w277_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w277_3 : List Int := [1,-6,-6,-1,6,1,1,6,-1,-6,1,1]
private theorem k277_3 : ClosedSkeleton12 w277_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w277_4 : List Int := [-1,-1,-1,-6,1,-6,1,6,-1,-6,1,1]
private theorem k277_4 : ClosedSkeleton12 w277_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w277_5 : List Int := [1,1,1,-6,1,-6,1,6,-1,-6,1,1]
private theorem k277_5 : ClosedSkeleton12 w277_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w277_6 : List Int := [-6,1,-6,-6,-6,-6,1,6,-1,-6,1,1]
private theorem k277_6 : ClosedSkeleton12 w277_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w277_7 : List Int := [-6,1,6,-1,-1,6,1,6,-1,-6,1,1]
private theorem k277_7 : ClosedSkeleton12 w277_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w277_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w277_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w277_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w277_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w277_7 28 (by decide +kernel))
private def w277_8 : List Int := [6,6,1,6,-1,6,1,6,-1,-6,1,1]
private theorem k277_8 : ClosedSkeleton12 w277_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w277_9 : List Int := [-6,1,6,1,1,6,1,6,-1,-6,1,1]
private theorem k277_9 : ClosedSkeleton12 w277_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w277_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w277_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w277_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w277_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w277_9 28 (by decide +kernel))
private def w277_10 : List Int := [6,6,1,6,1,6,1,6,-1,-6,1,1]
private theorem k277_10 : ClosedSkeleton12 w277_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w277_11 : List Int := [1,1,-6,-1,6,6,1,6,-1,-6,1,1]
private theorem k277_11 : ClosedSkeleton12 w277_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w277_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w277_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w277_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w277_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w277_11 28 (by decide +kernel))
def bucket277 : List (List Int) := [w277_0,w277_1,w277_2,w277_3,w277_4,w277_5,w277_6,w277_7,w277_8,w277_9,w277_10,w277_11]
private theorem cov277 : dfaShardWords suffix277 6 = bucket277 := by decide +kernel
theorem close277 (v : List Int) (hv : v ∈ dfaShardWords suffix277 6) : ClosedSkeleton12 v := by
  rw [cov277] at hv
  simp only [bucket277,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k277_0
  · exact hv.symm ▸ k277_1
  · exact hv.symm ▸ k277_2
  · exact hv.symm ▸ k277_3
  · exact hv.symm ▸ k277_4
  · exact hv.symm ▸ k277_5
  · exact hv.symm ▸ k277_6
  · exact hv.symm ▸ k277_7
  · exact hv.symm ▸ k277_8
  · exact hv.symm ▸ k277_9
  · exact hv.symm ▸ k277_10
  · exact hv.symm ▸ k277_11
#print axioms close277
end AK3.Cost13.Batch
