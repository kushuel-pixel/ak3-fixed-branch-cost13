import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix373 : List Int := [-6,1,6,1,-6,1]
private def w373_0 : List Int := [6,6,-1,-6,-1,-1,-6,1,6,1,-6,1]
private theorem k373_0 : ClosedSkeleton12 w373_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w373_1 : List Int := [-1,-1,6,-1,-6,-1,-6,1,6,1,-6,1]
private theorem k373_1 : ClosedSkeleton12 w373_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w373_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w373_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w373_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w373_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w373_1 28 (by decide +kernel))
private def w373_2 : List Int := [1,6,-1,6,6,-1,-6,1,6,1,-6,1]
private theorem k373_2 : ClosedSkeleton12 w373_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w373_3 : List Int := [-1,6,1,1,1,1,-6,1,6,1,-6,1]
private theorem k373_3 : ClosedSkeleton12 w373_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w373_4 : List Int := [-6,-6,-6,-1,6,1,-6,1,6,1,-6,1]
private theorem k373_4 : ClosedSkeleton12 w373_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w373_5 : List Int := [6,6,6,-1,6,1,-6,1,6,1,-6,1]
private theorem k373_5 : ClosedSkeleton12 w373_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w373_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w373_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w373_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w373_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w373_5 28 (by decide +kernel))
private def w373_6 : List Int := [-1,-6,-6,-1,-1,-6,-6,1,6,1,-6,1]
private theorem k373_6 : ClosedSkeleton12 w373_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w373_7 : List Int := [-6,1,1,-6,1,-6,-6,1,6,1,-6,1]
private theorem k373_7 : ClosedSkeleton12 w373_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w373_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w373_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w373_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w373_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w373_7 28 (by decide +kernel))
private def w373_8 : List Int := [1,1,-6,-6,1,-6,-6,1,6,1,-6,1]
private theorem k373_8 : ClosedSkeleton12 w373_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w373_9 : List Int := [-1,6,-1,-1,-6,-6,-6,1,6,1,-6,1]
private theorem k373_9 : ClosedSkeleton12 w373_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w373_10 : List Int := [-6,-1,-6,1,-6,-6,-6,1,6,1,-6,1]
private theorem k373_10 : ClosedSkeleton12 w373_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket373 : List (List Int) := [w373_0,w373_1,w373_2,w373_3,w373_4,w373_5,w373_6,w373_7,w373_8,w373_9,w373_10]
private theorem cov373 : dfaShardWords suffix373 6 = bucket373 := by decide +kernel
theorem close373 (v : List Int) (hv : v ∈ dfaShardWords suffix373 6) : ClosedSkeleton12 v := by
  rw [cov373] at hv
  simp only [bucket373,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k373_0
  · exact hv.symm ▸ k373_1
  · exact hv.symm ▸ k373_2
  · exact hv.symm ▸ k373_3
  · exact hv.symm ▸ k373_4
  · exact hv.symm ▸ k373_5
  · exact hv.symm ▸ k373_6
  · exact hv.symm ▸ k373_7
  · exact hv.symm ▸ k373_8
  · exact hv.symm ▸ k373_9
  · exact hv.symm ▸ k373_10
#print axioms close373
end AK3.Cost13.Batch
