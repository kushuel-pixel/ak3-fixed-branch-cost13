import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix189 : List Int := [1,1,1,1,6,-1]
private def w189_0 : List Int := [-6,1,1,1,1,1,1,1,1,1,6,-1]
private theorem k189_0 : ClosedSkeleton12 w189_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w189_1 : List Int := [1,1,-6,1,1,1,1,1,1,1,6,-1]
private theorem k189_1 : ClosedSkeleton12 w189_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w189_2 : List Int := [1,-6,-6,-6,1,-6,1,1,1,1,6,-1]
private theorem k189_2 : ClosedSkeleton12 w189_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w189_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w189_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w189_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w189_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w189_2 28 (by decide +kernel))
private def w189_3 : List Int := [1,6,6,6,1,-6,1,1,1,1,6,-1]
private theorem k189_3 : ClosedSkeleton12 w189_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w189_4 : List Int := [-1,6,-1,-1,-1,6,1,1,1,1,6,-1]
private theorem k189_4 : ClosedSkeleton12 w189_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w189_5 : List Int := [-1,6,1,1,1,6,1,1,1,1,6,-1]
private theorem k189_5 : ClosedSkeleton12 w189_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w189_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w189_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w189_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w189_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w189_5 28 (by decide +kernel))
private def w189_6 : List Int := [-6,-6,-6,-1,6,6,1,1,1,1,6,-1]
private theorem k189_6 : ClosedSkeleton12 w189_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w189_7 : List Int := [6,6,6,-1,6,6,1,1,1,1,6,-1]
private theorem k189_7 : ClosedSkeleton12 w189_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w189_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w189_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w189_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w189_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w189_7 28 (by decide +kernel))
def bucket189 : List (List Int) := [w189_0,w189_1,w189_2,w189_3,w189_4,w189_5,w189_6,w189_7]
private theorem cov189 : dfaShardWords suffix189 6 = bucket189 := by decide +kernel
theorem close189 (v : List Int) (hv : v ∈ dfaShardWords suffix189 6) : ClosedSkeleton12 v := by
  rw [cov189] at hv
  simp only [bucket189,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k189_0
  · exact hv.symm ▸ k189_1
  · exact hv.symm ▸ k189_2
  · exact hv.symm ▸ k189_3
  · exact hv.symm ▸ k189_4
  · exact hv.symm ▸ k189_5
  · exact hv.symm ▸ k189_6
  · exact hv.symm ▸ k189_7
#print axioms close189
end AK3.Cost13.Batch
