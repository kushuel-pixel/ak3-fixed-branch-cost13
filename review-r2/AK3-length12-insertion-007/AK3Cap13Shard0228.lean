import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix228 : List Int := [-1,-6,1,6,6,-1]
private def w228_0 : List Int := [6,1,1,-6,-1,-1,-1,-6,1,6,6,-1]
private theorem k228_0 : ClosedSkeleton12 w228_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w228_1 : List Int := [6,1,1,6,-1,-1,-1,-6,1,6,6,-1]
private theorem k228_1 : ClosedSkeleton12 w228_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w228_2 : List Int := [1,6,-1,-1,-6,-1,-1,-6,1,6,6,-1]
private theorem k228_2 : ClosedSkeleton12 w228_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w228_3 : List Int := [-6,1,-6,1,6,-1,-1,-6,1,6,6,-1]
private theorem k228_3 : ClosedSkeleton12 w228_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w228_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w228_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w228_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w228_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w228_3 28 (by decide +kernel))
private def w228_4 : List Int := [1,1,-6,-1,-1,-6,-1,-6,1,6,6,-1]
private theorem k228_4 : ClosedSkeleton12 w228_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w228_5 : List Int := [1,-6,-1,6,-1,6,-1,-6,1,6,6,-1]
private theorem k228_5 : ClosedSkeleton12 w228_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w228_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w228_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w228_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w228_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w228_5 28 (by decide +kernel))
private def w228_6 : List Int := [1,-6,1,6,-1,6,-1,-6,1,6,6,-1]
private theorem k228_6 : ClosedSkeleton12 w228_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w228_7 : List Int := [-6,-1,-6,-6,1,6,-1,-6,1,6,6,-1]
private theorem k228_7 : ClosedSkeleton12 w228_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w228_8 : List Int := [-1,6,6,1,6,6,-1,-6,1,6,6,-1]
private theorem k228_8 : ClosedSkeleton12 w228_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket228 : List (List Int) := [w228_0,w228_1,w228_2,w228_3,w228_4,w228_5,w228_6,w228_7,w228_8]
private theorem cov228 : dfaShardWords suffix228 6 = bucket228 := by decide +kernel
theorem close228 (v : List Int) (hv : v ∈ dfaShardWords suffix228 6) : ClosedSkeleton12 v := by
  rw [cov228] at hv
  simp only [bucket228,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k228_0
  · exact hv.symm ▸ k228_1
  · exact hv.symm ▸ k228_2
  · exact hv.symm ▸ k228_3
  · exact hv.symm ▸ k228_4
  · exact hv.symm ▸ k228_5
  · exact hv.symm ▸ k228_6
  · exact hv.symm ▸ k228_7
  · exact hv.symm ▸ k228_8
#print axioms close228
end AK3.Cost13.Batch
