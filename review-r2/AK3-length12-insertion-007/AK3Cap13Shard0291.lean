import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix291 : List Int := [1,1,-6,-6,1,1]
private def w291_0 : List Int := [6,-1,-1,-1,6,1,1,1,-6,-6,1,1]
private theorem k291_0 : ClosedSkeleton12 w291_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w291_1 : List Int := [6,1,1,1,6,1,1,1,-6,-6,1,1]
private theorem k291_1 : ClosedSkeleton12 w291_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w291_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w291_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w291_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w291_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w291_1 28 (by decide +kernel))
private def w291_2 : List Int := [-6,-1,-1,6,-1,-6,1,1,-6,-6,1,1]
private theorem k291_2 : ClosedSkeleton12 w291_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w291_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w291_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w291_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w291_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w291_2 28 (by decide +kernel))
private def w291_3 : List Int := [-6,-1,-1,6,1,-6,1,1,-6,-6,1,1]
private theorem k291_3 : ClosedSkeleton12 w291_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w291_4 : List Int := [6,1,-6,-1,-6,-6,1,1,-6,-6,1,1]
private theorem k291_4 : ClosedSkeleton12 w291_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w291_5 : List Int := [6,6,1,-6,-6,-6,1,1,-6,-6,1,1]
private theorem k291_5 : ClosedSkeleton12 w291_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w291_6 : List Int := [6,-1,-1,-6,-1,6,1,1,-6,-6,1,1]
private theorem k291_6 : ClosedSkeleton12 w291_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w291_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w291_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w291_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w291_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w291_6 28 (by decide +kernel))
private def w291_7 : List Int := [-6,1,6,-1,6,6,1,1,-6,-6,1,1]
private theorem k291_7 : ClosedSkeleton12 w291_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w291_8 : List Int := [-6,1,6,1,6,6,1,1,-6,-6,1,1]
private theorem k291_8 : ClosedSkeleton12 w291_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w291_9 : List Int := [6,6,1,6,6,6,1,1,-6,-6,1,1]
private theorem k291_9 : ClosedSkeleton12 w291_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket291 : List (List Int) := [w291_0,w291_1,w291_2,w291_3,w291_4,w291_5,w291_6,w291_7,w291_8,w291_9]
private theorem cov291 : dfaShardWords suffix291 6 = bucket291 := by decide +kernel
theorem close291 (v : List Int) (hv : v ∈ dfaShardWords suffix291 6) : ClosedSkeleton12 v := by
  rw [cov291] at hv
  simp only [bucket291,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k291_0
  · exact hv.symm ▸ k291_1
  · exact hv.symm ▸ k291_2
  · exact hv.symm ▸ k291_3
  · exact hv.symm ▸ k291_4
  · exact hv.symm ▸ k291_5
  · exact hv.symm ▸ k291_6
  · exact hv.symm ▸ k291_7
  · exact hv.symm ▸ k291_8
  · exact hv.symm ▸ k291_9
#print axioms close291
end AK3.Cost13.Batch
