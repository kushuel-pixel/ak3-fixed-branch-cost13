import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix861 : List Int := [-1,-6,-6,-6,1,6]
private def w861_0 : List Int := [1,1,-6,-1,-1,-1,-1,-6,-6,-6,1,6]
private theorem k861_0 : ClosedSkeleton12 w861_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w861_1 : List Int := [6,6,6,6,6,-1,-1,-6,-6,-6,1,6]
private theorem k861_1 : ClosedSkeleton12 w861_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w861_2 : List Int := [1,-6,-6,-6,1,-6,-1,-6,-6,-6,1,6]
private theorem k861_2 : ClosedSkeleton12 w861_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w861_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w861_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w861_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w861_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w861_2 28 (by decide +kernel))
private def w861_3 : List Int := [1,6,6,6,1,-6,-1,-6,-6,-6,1,6]
private theorem k861_3 : ClosedSkeleton12 w861_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w861_4 : List Int := [-1,6,-1,-1,-1,6,-1,-6,-6,-6,1,6]
private theorem k861_4 : ClosedSkeleton12 w861_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w861_5 : List Int := [-1,6,1,1,1,6,-1,-6,-6,-6,1,6]
private theorem k861_5 : ClosedSkeleton12 w861_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w861_6 : List Int := [-6,-6,-6,-1,6,6,-1,-6,-6,-6,1,6]
private theorem k861_6 : ClosedSkeleton12 w861_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w861_7 : List Int := [6,6,6,-1,6,6,-1,-6,-6,-6,1,6]
private theorem k861_7 : ClosedSkeleton12 w861_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket861 : List (List Int) := [w861_0,w861_1,w861_2,w861_3,w861_4,w861_5,w861_6,w861_7]
private theorem cov861 : dfaShardWords suffix861 6 = bucket861 := by decide +kernel
theorem close861 (v : List Int) (hv : v ∈ dfaShardWords suffix861 6) : ClosedSkeleton12 v := by
  rw [cov861] at hv
  simp only [bucket861,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k861_0
  · exact hv.symm ▸ k861_1
  · exact hv.symm ▸ k861_2
  · exact hv.symm ▸ k861_3
  · exact hv.symm ▸ k861_4
  · exact hv.symm ▸ k861_5
  · exact hv.symm ▸ k861_6
  · exact hv.symm ▸ k861_7
#print axioms close861
end AK3.Cost13.Batch
