import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix227 : List Int := [6,1,1,6,6,-1]
private def w227_0 : List Int := [-1,-6,-1,-6,-1,-1,6,1,1,6,6,-1]
private theorem k227_0 : ClosedSkeleton12 w227_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w227_1 : List Int := [-6,1,6,6,-1,-1,6,1,1,6,6,-1]
private theorem k227_1 : ClosedSkeleton12 w227_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w227_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w227_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w227_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w227_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w227_1 28 (by decide +kernel))
private def w227_2 : List Int := [-1,-6,-6,-1,-6,-1,6,1,1,6,6,-1]
private theorem k227_2 : ClosedSkeleton12 w227_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w227_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w227_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w227_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w227_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w227_2 28 (by decide +kernel))
private def w227_3 : List Int := [1,-6,-6,-1,6,-1,6,1,1,6,6,-1]
private theorem k227_3 : ClosedSkeleton12 w227_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w227_4 : List Int := [-1,6,-1,-6,1,1,6,1,1,6,6,-1]
private theorem k227_4 : ClosedSkeleton12 w227_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w227_5 : List Int := [1,6,-1,6,1,1,6,1,1,6,6,-1]
private theorem k227_5 : ClosedSkeleton12 w227_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w227_6 : List Int := [6,6,-1,-1,-6,1,6,1,1,6,6,-1]
private theorem k227_6 : ClosedSkeleton12 w227_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w227_7 : List Int := [-1,6,6,-1,-6,1,6,1,1,6,6,-1]
private theorem k227_7 : ClosedSkeleton12 w227_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w227_8 : List Int := [-6,-1,-1,6,6,1,6,1,1,6,6,-1]
private theorem k227_8 : ClosedSkeleton12 w227_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w227_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w227_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w227_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w227_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w227_8 28 (by decide +kernel))
def bucket227 : List (List Int) := [w227_0,w227_1,w227_2,w227_3,w227_4,w227_5,w227_6,w227_7,w227_8]
private theorem cov227 : dfaShardWords suffix227 6 = bucket227 := by decide +kernel
theorem close227 (v : List Int) (hv : v ∈ dfaShardWords suffix227 6) : ClosedSkeleton12 v := by
  rw [cov227] at hv
  simp only [bucket227,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k227_0
  · exact hv.symm ▸ k227_1
  · exact hv.symm ▸ k227_2
  · exact hv.symm ▸ k227_3
  · exact hv.symm ▸ k227_4
  · exact hv.symm ▸ k227_5
  · exact hv.symm ▸ k227_6
  · exact hv.symm ▸ k227_7
  · exact hv.symm ▸ k227_8
#print axioms close227
end AK3.Cost13.Batch
