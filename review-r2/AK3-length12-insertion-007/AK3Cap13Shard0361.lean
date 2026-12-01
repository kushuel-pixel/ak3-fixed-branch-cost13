import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix361 : List Int := [-6,-1,-6,1,-6,1]
private def w361_0 : List Int := [-1,-6,-1,-1,-1,-1,-6,-1,-6,1,-6,1]
private theorem k361_0 : ClosedSkeleton12 w361_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w361_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w361_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w361_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w361_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w361_0 28 (by decide +kernel))
private def w361_1 : List Int := [-1,-1,-1,-6,-1,-1,-6,-1,-6,1,-6,1]
private theorem k361_1 : ClosedSkeleton12 w361_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w361_2 : List Int := [1,1,1,-6,-1,-1,-6,-1,-6,1,-6,1]
private theorem k361_2 : ClosedSkeleton12 w361_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w361_3 : List Int := [-6,-6,-6,-1,-6,-1,-6,-1,-6,1,-6,1]
private theorem k361_3 : ClosedSkeleton12 w361_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w361_4 : List Int := [6,6,6,-1,-6,-1,-6,-1,-6,1,-6,1]
private theorem k361_4 : ClosedSkeleton12 w361_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w361_5 : List Int := [-6,-1,-6,-6,-6,-1,-6,-1,-6,1,-6,1]
private theorem k361_5 : ClosedSkeleton12 w361_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w361_6 : List Int := [-6,-1,6,6,6,-1,-6,-1,-6,1,-6,1]
private theorem k361_6 : ClosedSkeleton12 w361_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w361_7 : List Int := [6,-1,-1,-1,6,1,-6,-1,-6,1,-6,1]
private theorem k361_7 : ClosedSkeleton12 w361_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w361_8 : List Int := [6,1,1,1,6,1,-6,-1,-6,1,-6,1]
private theorem k361_8 : ClosedSkeleton12 w361_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w361_9 : List Int := [-6,-1,-1,6,-1,-6,-6,-1,-6,1,-6,1]
private theorem k361_9 : ClosedSkeleton12 w361_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w361_10 : List Int := [-6,-1,-1,6,1,-6,-6,-1,-6,1,-6,1]
private theorem k361_10 : ClosedSkeleton12 w361_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w361_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w361_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w361_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w361_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w361_10 28 (by decide +kernel))
private def w361_11 : List Int := [6,1,-6,-1,-6,-6,-6,-1,-6,1,-6,1]
private theorem k361_11 : ClosedSkeleton12 w361_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w361_12 : List Int := [6,6,1,-6,-6,-6,-6,-1,-6,1,-6,1]
private theorem k361_12 : ClosedSkeleton12 w361_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket361 : List (List Int) := [w361_0,w361_1,w361_2,w361_3,w361_4,w361_5,w361_6,w361_7,w361_8,w361_9,w361_10,w361_11,w361_12]
private theorem cov361 : dfaShardWords suffix361 6 = bucket361 := by decide +kernel
theorem close361 (v : List Int) (hv : v ∈ dfaShardWords suffix361 6) : ClosedSkeleton12 v := by
  rw [cov361] at hv
  simp only [bucket361,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k361_0
  · exact hv.symm ▸ k361_1
  · exact hv.symm ▸ k361_2
  · exact hv.symm ▸ k361_3
  · exact hv.symm ▸ k361_4
  · exact hv.symm ▸ k361_5
  · exact hv.symm ▸ k361_6
  · exact hv.symm ▸ k361_7
  · exact hv.symm ▸ k361_8
  · exact hv.symm ▸ k361_9
  · exact hv.symm ▸ k361_10
  · exact hv.symm ▸ k361_11
  · exact hv.symm ▸ k361_12
#print axioms close361
end AK3.Cost13.Batch
