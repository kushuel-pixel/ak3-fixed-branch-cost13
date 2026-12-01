import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix30 : List Int := [-1,-6,-1,-6,-1,-1]
private def w30_0 : List Int := [1,6,1,6,-1,-1,-1,-6,-1,-6,-1,-1]
private theorem k30_0 : ClosedSkeleton12 w30_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w30_1 : List Int := [6,1,6,6,-1,-1,-1,-6,-1,-6,-1,-1]
private theorem k30_1 : ClosedSkeleton12 w30_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w30_2 : List Int := [6,6,-1,-1,-6,-1,-1,-6,-1,-6,-1,-1]
private theorem k30_2 : ClosedSkeleton12 w30_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w30_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w30_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w30_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w30_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w30_2 28 (by decide +kernel))
private def w30_3 : List Int := [-1,6,6,-1,-6,-1,-1,-6,-1,-6,-1,-1]
private theorem k30_3 : ClosedSkeleton12 w30_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w30_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w30_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w30_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w30_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w30_3 28 (by decide +kernel))
private def w30_4 : List Int := [-6,-1,-1,6,6,-1,-1,-6,-1,-6,-1,-1]
private theorem k30_4 : ClosedSkeleton12 w30_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w30_5 : List Int := [6,6,-1,-6,-1,-6,-1,-6,-1,-6,-1,-1]
private theorem k30_5 : ClosedSkeleton12 w30_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w30_6 : List Int := [-6,-1,-6,1,1,-6,-1,-6,-1,-6,-1,-1]
private theorem k30_6 : ClosedSkeleton12 w30_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w30_7 : List Int := [-1,-1,6,-1,-6,-6,-1,-6,-1,-6,-1,-1]
private theorem k30_7 : ClosedSkeleton12 w30_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w30_8 : List Int := [6,1,6,-1,-1,6,-1,-6,-1,-6,-1,-1]
private theorem k30_8 : ClosedSkeleton12 w30_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w30_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w30_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w30_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w30_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w30_8 28 (by decide +kernel))
private def w30_9 : List Int := [-6,-6,1,6,1,6,-1,-6,-1,-6,-1,-1]
private theorem k30_9 : ClosedSkeleton12 w30_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w30_10 : List Int := [1,1,6,-1,6,6,-1,-6,-1,-6,-1,-1]
private theorem k30_10 : ClosedSkeleton12 w30_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket30 : List (List Int) := [w30_0,w30_1,w30_2,w30_3,w30_4,w30_5,w30_6,w30_7,w30_8,w30_9,w30_10]
private theorem cov30 : dfaShardWords suffix30 6 = bucket30 := by decide +kernel
theorem close30 (v : List Int) (hv : v ∈ dfaShardWords suffix30 6) : ClosedSkeleton12 v := by
  rw [cov30] at hv
  simp only [bucket30,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k30_0
  · exact hv.symm ▸ k30_1
  · exact hv.symm ▸ k30_2
  · exact hv.symm ▸ k30_3
  · exact hv.symm ▸ k30_4
  · exact hv.symm ▸ k30_5
  · exact hv.symm ▸ k30_6
  · exact hv.symm ▸ k30_7
  · exact hv.symm ▸ k30_8
  · exact hv.symm ▸ k30_9
  · exact hv.symm ▸ k30_10
#print axioms close30
end AK3.Cost13.Batch
