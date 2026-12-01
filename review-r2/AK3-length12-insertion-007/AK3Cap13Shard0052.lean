import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix52 : List Int := [1,-6,-6,-6,-1,-1]
private def w52_0 : List Int := [1,1,1,1,1,1,1,-6,-6,-6,-1,-1]
private theorem k52_0 : ClosedSkeleton12 w52_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w52_1 : List Int := [6,6,-1,-6,-6,1,1,-6,-6,-6,-1,-1]
private theorem k52_1 : ClosedSkeleton12 w52_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w52_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w52_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w52_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w52_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w52_1 28 (by decide +kernel))
private def w52_2 : List Int := [1,6,1,-6,-1,-6,1,-6,-6,-6,-1,-1]
private theorem k52_2 : ClosedSkeleton12 w52_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w52_3 : List Int := [6,-1,-6,-6,1,-6,1,-6,-6,-6,-1,-1]
private theorem k52_3 : ClosedSkeleton12 w52_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w52_4 : List Int := [6,-1,6,6,1,-6,1,-6,-6,-6,-1,-1]
private theorem k52_4 : ClosedSkeleton12 w52_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w52_5 : List Int := [-1,6,6,1,-6,-6,1,-6,-6,-6,-1,-1]
private theorem k52_5 : ClosedSkeleton12 w52_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w52_6 : List Int := [-6,-6,-6,-6,-6,-6,1,-6,-6,-6,-1,-1]
private theorem k52_6 : ClosedSkeleton12 w52_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w52_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w52_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w52_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w52_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w52_6 28 (by decide +kernel))
private def w52_7 : List Int := [1,1,-6,-1,-1,6,1,-6,-6,-6,-1,-1]
private theorem k52_7 : ClosedSkeleton12 w52_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w52_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w52_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w52_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w52_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w52_7 28 (by decide +kernel))
private def w52_8 : List Int := [6,6,6,6,6,6,1,-6,-6,-6,-1,-1]
private theorem k52_8 : ClosedSkeleton12 w52_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w52_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w52_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w52_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w52_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w52_8 28 (by decide +kernel))
def bucket52 : List (List Int) := [w52_0,w52_1,w52_2,w52_3,w52_4,w52_5,w52_6,w52_7,w52_8]
private theorem cov52 : dfaShardWords suffix52 6 = bucket52 := by decide +kernel
theorem close52 (v : List Int) (hv : v ∈ dfaShardWords suffix52 6) : ClosedSkeleton12 v := by
  rw [cov52] at hv
  simp only [bucket52,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k52_0
  · exact hv.symm ▸ k52_1
  · exact hv.symm ▸ k52_2
  · exact hv.symm ▸ k52_3
  · exact hv.symm ▸ k52_4
  · exact hv.symm ▸ k52_5
  · exact hv.symm ▸ k52_6
  · exact hv.symm ▸ k52_7
  · exact hv.symm ▸ k52_8
#print axioms close52
end AK3.Cost13.Batch
