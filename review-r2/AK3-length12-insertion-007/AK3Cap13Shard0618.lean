import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix618 : List Int := [-1,-6,-6,-6,1,-6]
private def w618_0 : List Int := [1,1,6,-1,-1,-1,-1,-6,-6,-6,1,-6]
private theorem k618_0 : ClosedSkeleton12 w618_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w618_1 : List Int := [1,6,-1,-6,-1,-1,-1,-6,-6,-6,1,-6]
private theorem k618_1 : ClosedSkeleton12 w618_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w618_2 : List Int := [-1,-6,-6,1,-6,-1,-1,-6,-6,-6,1,-6]
private theorem k618_2 : ClosedSkeleton12 w618_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w618_3 : List Int := [-1,-6,-6,1,6,-1,-1,-6,-6,-6,1,-6]
private theorem k618_3 : ClosedSkeleton12 w618_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w618_4 : List Int := [-1,-6,-1,-1,-1,-6,-1,-6,-6,-6,1,-6]
private theorem k618_4 : ClosedSkeleton12 w618_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w618_5 : List Int := [-1,-1,-1,-6,-1,-6,-1,-6,-6,-6,1,-6]
private theorem k618_5 : ClosedSkeleton12 w618_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w618_6 : List Int := [1,1,1,-6,-1,-6,-1,-6,-6,-6,1,-6]
private theorem k618_6 : ClosedSkeleton12 w618_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w618_7 : List Int := [-1,-6,1,1,1,-6,-1,-6,-6,-6,1,-6]
private theorem k618_7 : ClosedSkeleton12 w618_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w618_8 : List Int := [-6,-6,-6,-1,-6,-6,-1,-6,-6,-6,1,-6]
private theorem k618_8 : ClosedSkeleton12 w618_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w618_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w618_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w618_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w618_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w618_8 28 (by decide +kernel))
private def w618_9 : List Int := [6,6,6,-1,-6,-6,-1,-6,-6,-6,1,-6]
private theorem k618_9 : ClosedSkeleton12 w618_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w618_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w618_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w618_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w618_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w618_9 28 (by decide +kernel))
private def w618_10 : List Int := [-6,-1,-6,-6,-6,-6,-1,-6,-6,-6,1,-6]
private theorem k618_10 : ClosedSkeleton12 w618_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w618_11 : List Int := [1,-6,-6,-6,1,6,-1,-6,-6,-6,1,-6]
private theorem k618_11 : ClosedSkeleton12 w618_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w618_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w618_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w618_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w618_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w618_11 28 (by decide +kernel))
private def w618_12 : List Int := [1,6,6,6,1,6,-1,-6,-6,-6,1,-6]
private theorem k618_12 : ClosedSkeleton12 w618_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket618 : List (List Int) := [w618_0,w618_1,w618_2,w618_3,w618_4,w618_5,w618_6,w618_7,w618_8,w618_9,w618_10,w618_11,w618_12]
private theorem cov618 : dfaShardWords suffix618 6 = bucket618 := by decide +kernel
theorem close618 (v : List Int) (hv : v ∈ dfaShardWords suffix618 6) : ClosedSkeleton12 v := by
  rw [cov618] at hv
  simp only [bucket618,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k618_0
  · exact hv.symm ▸ k618_1
  · exact hv.symm ▸ k618_2
  · exact hv.symm ▸ k618_3
  · exact hv.symm ▸ k618_4
  · exact hv.symm ▸ k618_5
  · exact hv.symm ▸ k618_6
  · exact hv.symm ▸ k618_7
  · exact hv.symm ▸ k618_8
  · exact hv.symm ▸ k618_9
  · exact hv.symm ▸ k618_10
  · exact hv.symm ▸ k618_11
  · exact hv.symm ▸ k618_12
#print axioms close618
end AK3.Cost13.Batch
