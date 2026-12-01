import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix818 : List Int := [6,6,1,1,1,6]
private def w818_0 : List Int := [6,-1,-6,1,-6,-1,6,6,1,1,1,6]
private theorem k818_0 : ClosedSkeleton12 w818_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w818_1 : List Int := [6,-1,6,1,-6,-1,6,6,1,1,1,6]
private theorem k818_1 : ClosedSkeleton12 w818_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w818_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w818_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w818_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w818_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w818_1 28 (by decide +kernel))
private def w818_2 : List Int := [-1,-6,-1,-1,6,-1,6,6,1,1,1,6]
private theorem k818_2 : ClosedSkeleton12 w818_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w818_3 : List Int := [6,1,6,-1,-6,1,6,6,1,1,1,6]
private theorem k818_3 : ClosedSkeleton12 w818_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w818_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w818_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w818_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w818_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w818_3 28 (by decide +kernel))
private def w818_4 : List Int := [1,-6,-1,-1,6,1,6,6,1,1,1,6]
private theorem k818_4 : ClosedSkeleton12 w818_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w818_5 : List Int := [1,-6,1,1,6,1,6,6,1,1,1,6]
private theorem k818_5 : ClosedSkeleton12 w818_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w818_6 : List Int := [-6,-1,-1,-1,-1,6,6,6,1,1,1,6]
private theorem k818_6 : ClosedSkeleton12 w818_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w818_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w818_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w818_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w818_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w818_6 28 (by decide +kernel))
def bucket818 : List (List Int) := [w818_0,w818_1,w818_2,w818_3,w818_4,w818_5,w818_6]
private theorem cov818 : dfaShardWords suffix818 6 = bucket818 := by decide +kernel
theorem close818 (v : List Int) (hv : v ∈ dfaShardWords suffix818 6) : ClosedSkeleton12 v := by
  rw [cov818] at hv
  simp only [bucket818,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k818_0
  · exact hv.symm ▸ k818_1
  · exact hv.symm ▸ k818_2
  · exact hv.symm ▸ k818_3
  · exact hv.symm ▸ k818_4
  · exact hv.symm ▸ k818_5
  · exact hv.symm ▸ k818_6
#print axioms close818
end AK3.Cost13.Batch
