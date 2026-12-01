import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix490 : List Int := [1,-6,-1,-1,-1,-6]
private def w490_0 : List Int := [6,6,6,6,6,1,1,-6,-1,-1,-1,-6]
private theorem k490_0 : ClosedSkeleton12 w490_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w490_1 : List Int := [-6,1,6,-1,-1,-6,1,-6,-1,-1,-1,-6]
private theorem k490_1 : ClosedSkeleton12 w490_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w490_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w490_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w490_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w490_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w490_1 28 (by decide +kernel))
private def w490_2 : List Int := [6,6,1,6,-1,-6,1,-6,-1,-1,-1,-6]
private theorem k490_2 : ClosedSkeleton12 w490_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w490_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w490_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w490_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w490_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w490_2 28 (by decide +kernel))
private def w490_3 : List Int := [-6,1,6,1,1,-6,1,-6,-1,-1,-1,-6]
private theorem k490_3 : ClosedSkeleton12 w490_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w490_4 : List Int := [6,6,1,6,1,-6,1,-6,-1,-1,-1,-6]
private theorem k490_4 : ClosedSkeleton12 w490_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w490_5 : List Int := [-1,-6,-1,-6,-6,-6,1,-6,-1,-1,-1,-6]
private theorem k490_5 : ClosedSkeleton12 w490_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w490_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w490_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w490_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w490_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w490_5 28 (by decide +kernel))
private def w490_6 : List Int := [-6,-6,1,-6,-1,6,1,-6,-1,-1,-1,-6]
private theorem k490_6 : ClosedSkeleton12 w490_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w490_7 : List Int := [6,1,-6,1,1,6,1,-6,-1,-1,-1,-6]
private theorem k490_7 : ClosedSkeleton12 w490_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w490_8 : List Int := [-1,-6,-1,6,6,6,1,-6,-1,-1,-1,-6]
private theorem k490_8 : ClosedSkeleton12 w490_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket490 : List (List Int) := [w490_0,w490_1,w490_2,w490_3,w490_4,w490_5,w490_6,w490_7,w490_8]
private theorem cov490 : dfaShardWords suffix490 6 = bucket490 := by decide +kernel
theorem close490 (v : List Int) (hv : v ∈ dfaShardWords suffix490 6) : ClosedSkeleton12 v := by
  rw [cov490] at hv
  simp only [bucket490,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k490_0
  · exact hv.symm ▸ k490_1
  · exact hv.symm ▸ k490_2
  · exact hv.symm ▸ k490_3
  · exact hv.symm ▸ k490_4
  · exact hv.symm ▸ k490_5
  · exact hv.symm ▸ k490_6
  · exact hv.symm ▸ k490_7
  · exact hv.symm ▸ k490_8
#print axioms close490
end AK3.Cost13.Batch
