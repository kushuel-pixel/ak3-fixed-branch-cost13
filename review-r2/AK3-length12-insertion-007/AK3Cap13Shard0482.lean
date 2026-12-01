import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix482 : List Int := [6,1,6,6,6,1]
private def w482_0 : List Int := [1,1,6,6,-1,-1,6,1,6,6,6,1]
private theorem k482_0 : ClosedSkeleton12 w482_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w482_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w482_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w482_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w482_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w482_0 28 (by decide +kernel))
private def w482_1 : List Int := [-6,1,6,-1,-6,-1,6,1,6,6,6,1]
private theorem k482_1 : ClosedSkeleton12 w482_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w482_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w482_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w482_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w482_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w482_1 28 (by decide +kernel))
private def w482_2 : List Int := [-6,1,6,1,-6,-1,6,1,6,6,6,1]
private theorem k482_2 : ClosedSkeleton12 w482_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w482_3 : List Int := [6,1,-6,-1,6,-1,6,1,6,6,6,1]
private theorem k482_3 : ClosedSkeleton12 w482_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w482_4 : List Int := [-1,-6,-6,-6,-6,1,6,1,6,6,6,1]
private theorem k482_4 : ClosedSkeleton12 w482_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w482_5 : List Int := [1,6,1,-6,-1,6,6,1,6,6,6,1]
private theorem k482_5 : ClosedSkeleton12 w482_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w482_6 : List Int := [6,-1,-6,-6,1,6,6,1,6,6,6,1]
private theorem k482_6 : ClosedSkeleton12 w482_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w482_7 : List Int := [6,-1,6,6,1,6,6,1,6,6,6,1]
private theorem k482_7 : ClosedSkeleton12 w482_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket482 : List (List Int) := [w482_0,w482_1,w482_2,w482_3,w482_4,w482_5,w482_6,w482_7]
private theorem cov482 : dfaShardWords suffix482 6 = bucket482 := by decide +kernel
theorem close482 (v : List Int) (hv : v ∈ dfaShardWords suffix482 6) : ClosedSkeleton12 v := by
  rw [cov482] at hv
  simp only [bucket482,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k482_0
  · exact hv.symm ▸ k482_1
  · exact hv.symm ▸ k482_2
  · exact hv.symm ▸ k482_3
  · exact hv.symm ▸ k482_4
  · exact hv.symm ▸ k482_5
  · exact hv.symm ▸ k482_6
  · exact hv.symm ▸ k482_7
#print axioms close482
end AK3.Cost13.Batch
