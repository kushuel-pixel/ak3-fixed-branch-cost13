import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix808 : List Int := [1,6,6,6,-1,6]
private def w808_0 : List Int := [-6,1,1,1,1,1,1,6,6,6,-1,6]
private theorem k808_0 : ClosedSkeleton12 w808_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w808_1 : List Int := [1,1,-6,1,1,1,1,6,6,6,-1,6]
private theorem k808_1 : ClosedSkeleton12 w808_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w808_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w808_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w808_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w808_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w808_1 28 (by decide +kernel))
private def w808_2 : List Int := [1,-6,-6,-6,1,-6,1,6,6,6,-1,6]
private theorem k808_2 : ClosedSkeleton12 w808_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w808_3 : List Int := [1,6,6,6,1,-6,1,6,6,6,-1,6]
private theorem k808_3 : ClosedSkeleton12 w808_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w808_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w808_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w808_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w808_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w808_3 28 (by decide +kernel))
private def w808_4 : List Int := [-1,6,-1,-1,-1,6,1,6,6,6,-1,6]
private theorem k808_4 : ClosedSkeleton12 w808_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w808_5 : List Int := [-1,6,1,1,1,6,1,6,6,6,-1,6]
private theorem k808_5 : ClosedSkeleton12 w808_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w808_6 : List Int := [-6,-6,-6,-1,6,6,1,6,6,6,-1,6]
private theorem k808_6 : ClosedSkeleton12 w808_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w808_7 : List Int := [6,6,6,-1,6,6,1,6,6,6,-1,6]
private theorem k808_7 : ClosedSkeleton12 w808_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket808 : List (List Int) := [w808_0,w808_1,w808_2,w808_3,w808_4,w808_5,w808_6,w808_7]
private theorem cov808 : dfaShardWords suffix808 6 = bucket808 := by decide +kernel
theorem close808 (v : List Int) (hv : v ∈ dfaShardWords suffix808 6) : ClosedSkeleton12 v := by
  rw [cov808] at hv
  simp only [bucket808,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k808_0
  · exact hv.symm ▸ k808_1
  · exact hv.symm ▸ k808_2
  · exact hv.symm ▸ k808_3
  · exact hv.symm ▸ k808_4
  · exact hv.symm ▸ k808_5
  · exact hv.symm ▸ k808_6
  · exact hv.symm ▸ k808_7
#print axioms close808
end AK3.Cost13.Batch
