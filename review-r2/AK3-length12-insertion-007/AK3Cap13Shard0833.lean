import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix833 : List Int := [6,1,6,1,1,6]
private def w833_0 : List Int := [1,6,1,-6,-1,-1,6,1,6,1,1,6]
private theorem k833_0 : ClosedSkeleton12 w833_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w833_1 : List Int := [-1,6,6,1,-6,-1,6,1,6,1,1,6]
private theorem k833_1 : ClosedSkeleton12 w833_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w833_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w833_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w833_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w833_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w833_1 28 (by decide +kernel))
private def w833_2 : List Int := [-6,-6,-6,-6,-6,-1,6,1,6,1,1,6]
private theorem k833_2 : ClosedSkeleton12 w833_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w833_3 : List Int := [6,1,1,1,1,1,6,1,6,1,1,6]
private theorem k833_3 : ClosedSkeleton12 w833_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w833_4 : List Int := [-1,-6,1,-6,1,1,6,1,6,1,1,6]
private theorem k833_4 : ClosedSkeleton12 w833_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w833_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w833_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w833_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w833_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w833_4 28 (by decide +kernel))
private def w833_5 : List Int := [1,-6,-6,1,-6,1,6,1,6,1,1,6]
private theorem k833_5 : ClosedSkeleton12 w833_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w833_6 : List Int := [-1,-1,-1,6,-1,6,6,1,6,1,1,6]
private theorem k833_6 : ClosedSkeleton12 w833_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w833_7 : List Int := [1,1,1,6,-1,6,6,1,6,1,1,6]
private theorem k833_7 : ClosedSkeleton12 w833_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w833_8 : List Int := [6,-1,6,6,6,6,6,1,6,1,1,6]
private theorem k833_8 : ClosedSkeleton12 w833_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket833 : List (List Int) := [w833_0,w833_1,w833_2,w833_3,w833_4,w833_5,w833_6,w833_7,w833_8]
private theorem cov833 : dfaShardWords suffix833 6 = bucket833 := by decide +kernel
theorem close833 (v : List Int) (hv : v ∈ dfaShardWords suffix833 6) : ClosedSkeleton12 v := by
  rw [cov833] at hv
  simp only [bucket833,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k833_0
  · exact hv.symm ▸ k833_1
  · exact hv.symm ▸ k833_2
  · exact hv.symm ▸ k833_3
  · exact hv.symm ▸ k833_4
  · exact hv.symm ▸ k833_5
  · exact hv.symm ▸ k833_6
  · exact hv.symm ▸ k833_7
  · exact hv.symm ▸ k833_8
#print axioms close833
end AK3.Cost13.Batch
