import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix737 : List Int := [6,6,-1,-1,-1,6]
private def w737_0 : List Int := [6,-1,-6,1,-6,-1,6,6,-1,-1,-1,6]
private theorem k737_0 : ClosedSkeleton12 w737_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w737_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w737_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w737_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w737_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w737_0 28 (by decide +kernel))
private def w737_1 : List Int := [6,-1,6,1,-6,-1,6,6,-1,-1,-1,6]
private theorem k737_1 : ClosedSkeleton12 w737_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w737_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w737_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w737_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w737_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w737_1 28 (by decide +kernel))
private def w737_2 : List Int := [-1,-6,-1,-1,6,-1,6,6,-1,-1,-1,6]
private theorem k737_2 : ClosedSkeleton12 w737_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w737_3 : List Int := [6,1,6,-1,-6,1,6,6,-1,-1,-1,6]
private theorem k737_3 : ClosedSkeleton12 w737_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w737_4 : List Int := [1,-6,-1,-1,6,1,6,6,-1,-1,-1,6]
private theorem k737_4 : ClosedSkeleton12 w737_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w737_5 : List Int := [1,-6,1,1,6,1,6,6,-1,-1,-1,6]
private theorem k737_5 : ClosedSkeleton12 w737_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w737_6 : List Int := [-6,-1,-1,-1,-1,6,6,6,-1,-1,-1,6]
private theorem k737_6 : ClosedSkeleton12 w737_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket737 : List (List Int) := [w737_0,w737_1,w737_2,w737_3,w737_4,w737_5,w737_6]
private theorem cov737 : dfaShardWords suffix737 6 = bucket737 := by decide +kernel
theorem close737 (v : List Int) (hv : v ∈ dfaShardWords suffix737 6) : ClosedSkeleton12 v := by
  rw [cov737] at hv
  simp only [bucket737,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k737_0
  · exact hv.symm ▸ k737_1
  · exact hv.symm ▸ k737_2
  · exact hv.symm ▸ k737_3
  · exact hv.symm ▸ k737_4
  · exact hv.symm ▸ k737_5
  · exact hv.symm ▸ k737_6
#print axioms close737
end AK3.Cost13.Batch
