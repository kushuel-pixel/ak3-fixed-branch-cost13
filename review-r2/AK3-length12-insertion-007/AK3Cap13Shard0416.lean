import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix416 : List Int := [6,-1,-6,-1,6,1]
private def w416_0 : List Int := [6,-1,-1,-1,6,-1,6,-1,-6,-1,6,1]
private theorem k416_0 : ClosedSkeleton12 w416_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w416_1 : List Int := [6,1,1,1,6,-1,6,-1,-6,-1,6,1]
private theorem k416_1 : ClosedSkeleton12 w416_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w416_2 : List Int := [-1,-1,-1,-6,1,1,6,-1,-6,-1,6,1]
private theorem k416_2 : ClosedSkeleton12 w416_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w416_3 : List Int := [1,1,1,-6,1,1,6,-1,-6,-1,6,1]
private theorem k416_3 : ClosedSkeleton12 w416_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w416_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w416_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w416_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w416_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w416_3 28 (by decide +kernel))
private def w416_4 : List Int := [-6,1,-6,-6,-6,1,6,-1,-6,-1,6,1]
private theorem k416_4 : ClosedSkeleton12 w416_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w416_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w416_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w416_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w416_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w416_4 28 (by decide +kernel))
private def w416_5 : List Int := [-6,1,6,6,6,1,6,-1,-6,-1,6,1]
private theorem k416_5 : ClosedSkeleton12 w416_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w416_6 : List Int := [6,6,-1,6,6,6,6,-1,-6,-1,6,1]
private theorem k416_6 : ClosedSkeleton12 w416_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w416_7 : List Int := [-1,6,6,6,6,6,6,-1,-6,-1,6,1]
private theorem k416_7 : ClosedSkeleton12 w416_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket416 : List (List Int) := [w416_0,w416_1,w416_2,w416_3,w416_4,w416_5,w416_6,w416_7]
private theorem cov416 : dfaShardWords suffix416 6 = bucket416 := by decide +kernel
theorem close416 (v : List Int) (hv : v ∈ dfaShardWords suffix416 6) : ClosedSkeleton12 v := by
  rw [cov416] at hv
  simp only [bucket416,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k416_0
  · exact hv.symm ▸ k416_1
  · exact hv.symm ▸ k416_2
  · exact hv.symm ▸ k416_3
  · exact hv.symm ▸ k416_4
  · exact hv.symm ▸ k416_5
  · exact hv.symm ▸ k416_6
  · exact hv.symm ▸ k416_7
#print axioms close416
end AK3.Cost13.Batch
