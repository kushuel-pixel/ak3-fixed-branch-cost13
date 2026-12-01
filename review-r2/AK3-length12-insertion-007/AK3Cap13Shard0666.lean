import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix666 : List Int := [-1,-1,6,-1,-6,-6]
private def w666_0 : List Int := [1,6,1,-6,-1,-1,-1,-1,6,-1,-6,-6]
private theorem k666_0 : ClosedSkeleton12 w666_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w666_1 : List Int := [-1,6,6,1,-6,-1,-1,-1,6,-1,-6,-6]
private theorem k666_1 : ClosedSkeleton12 w666_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w666_2 : List Int := [-6,-6,-6,-6,-6,-1,-1,-1,6,-1,-6,-6]
private theorem k666_2 : ClosedSkeleton12 w666_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w666_3 : List Int := [-1,-1,-1,6,-1,-6,-1,-1,6,-1,-6,-6]
private theorem k666_3 : ClosedSkeleton12 w666_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w666_4 : List Int := [1,1,1,6,-1,-6,-1,-1,6,-1,-6,-6]
private theorem k666_4 : ClosedSkeleton12 w666_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w666_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w666_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w666_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w666_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inr (fifth_pilot_table_rejected (w666_4,28) (by decide)))
private def w666_5 : List Int := [6,-1,-6,-6,-6,-6,-1,-1,6,-1,-6,-6]
private theorem k666_5 : ClosedSkeleton12 w666_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w666_6 : List Int := [-1,-1,-1,6,-1,6,-1,-1,6,-1,-6,-6]
private theorem k666_6 : ClosedSkeleton12 w666_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w666_7 : List Int := [1,1,1,6,-1,6,-1,-1,6,-1,-6,-6]
private theorem k666_7 : ClosedSkeleton12 w666_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w666_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w666_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w666_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w666_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w666_7 28 (by decide +kernel))
private def w666_8 : List Int := [6,-1,6,6,6,6,-1,-1,6,-1,-6,-6]
private theorem k666_8 : ClosedSkeleton12 w666_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket666 : List (List Int) := [w666_0,w666_1,w666_2,w666_3,w666_4,w666_5,w666_6,w666_7,w666_8]
private theorem cov666 : dfaShardWords suffix666 6 = bucket666 := by decide +kernel
theorem close666 (v : List Int) (hv : v ∈ dfaShardWords suffix666 6) : ClosedSkeleton12 v := by
  rw [cov666] at hv
  simp only [bucket666,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k666_0
  · exact hv.symm ▸ k666_1
  · exact hv.symm ▸ k666_2
  · exact hv.symm ▸ k666_3
  · exact hv.symm ▸ k666_4
  · exact hv.symm ▸ k666_5
  · exact hv.symm ▸ k666_6
  · exact hv.symm ▸ k666_7
  · exact hv.symm ▸ k666_8
#print axioms close666
end AK3.Cost13.Batch
