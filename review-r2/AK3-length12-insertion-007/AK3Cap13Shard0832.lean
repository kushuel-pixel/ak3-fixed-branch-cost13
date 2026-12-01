import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix832 : List Int := [-6,1,6,1,1,6]
private def w832_0 : List Int := [1,6,1,-6,-1,-1,-6,1,6,1,1,6]
private theorem k832_0 : ClosedSkeleton12 w832_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w832_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w832_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w832_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w832_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w832_0 28 (by decide +kernel))
private def w832_1 : List Int := [-1,6,6,1,-6,-1,-6,1,6,1,1,6]
private theorem k832_1 : ClosedSkeleton12 w832_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w832_2 : List Int := [-6,-6,-6,-6,-6,-1,-6,1,6,1,1,6]
private theorem k832_2 : ClosedSkeleton12 w832_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w832_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w832_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w832_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w832_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w832_2 28 (by decide +kernel))
private def w832_3 : List Int := [6,1,1,1,1,1,-6,1,6,1,1,6]
private theorem k832_3 : ClosedSkeleton12 w832_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w832_4 : List Int := [-1,-6,1,-6,1,1,-6,1,6,1,1,6]
private theorem k832_4 : ClosedSkeleton12 w832_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w832_5 : List Int := [1,-6,-6,1,-6,1,-6,1,6,1,1,6]
private theorem k832_5 : ClosedSkeleton12 w832_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w832_6 : List Int := [-1,-1,-1,6,-1,-6,-6,1,6,1,1,6]
private theorem k832_6 : ClosedSkeleton12 w832_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w832_7 : List Int := [1,1,1,6,-1,-6,-6,1,6,1,1,6]
private theorem k832_7 : ClosedSkeleton12 w832_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w832_8 : List Int := [6,-1,-6,-6,-6,-6,-6,1,6,1,1,6]
private theorem k832_8 : ClosedSkeleton12 w832_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket832 : List (List Int) := [w832_0,w832_1,w832_2,w832_3,w832_4,w832_5,w832_6,w832_7,w832_8]
private theorem cov832 : dfaShardWords suffix832 6 = bucket832 := by decide +kernel
theorem close832 (v : List Int) (hv : v ∈ dfaShardWords suffix832 6) : ClosedSkeleton12 v := by
  rw [cov832] at hv
  simp only [bucket832,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k832_0
  · exact hv.symm ▸ k832_1
  · exact hv.symm ▸ k832_2
  · exact hv.symm ▸ k832_3
  · exact hv.symm ▸ k832_4
  · exact hv.symm ▸ k832_5
  · exact hv.symm ▸ k832_6
  · exact hv.symm ▸ k832_7
  · exact hv.symm ▸ k832_8
#print axioms close832
end AK3.Cost13.Batch
