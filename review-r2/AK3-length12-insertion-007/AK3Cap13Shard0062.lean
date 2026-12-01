import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix62 : List Int := [6,6,-1,6,-1,-1]
private def w62_0 : List Int := [6,6,-1,-6,-6,-1,6,6,-1,6,-1,-1]
private theorem k62_0 : ClosedSkeleton12 w62_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w62_1 : List Int := [-6,1,1,6,1,1,6,6,-1,6,-1,-1]
private theorem k62_1 : ClosedSkeleton12 w62_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w62_2 : List Int := [6,-1,-6,1,-6,1,6,6,-1,6,-1,-1]
private theorem k62_2 : ClosedSkeleton12 w62_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w62_3 : List Int := [6,-1,6,1,-6,1,6,6,-1,6,-1,-1]
private theorem k62_3 : ClosedSkeleton12 w62_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w62_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w62_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w62_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w62_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w62_3 28 (by decide +kernel))
private def w62_4 : List Int := [-1,-6,-1,-1,6,1,6,6,-1,6,-1,-1]
private theorem k62_4 : ClosedSkeleton12 w62_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w62_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w62_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w62_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w62_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w62_4 28 (by decide +kernel))
private def w62_5 : List Int := [-1,-1,-6,-1,-1,6,6,6,-1,6,-1,-1]
private theorem k62_5 : ClosedSkeleton12 w62_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w62_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w62_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w62_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w62_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w62_5 28 (by decide +kernel))
private def w62_6 : List Int := [-1,-1,-6,1,1,6,6,6,-1,6,-1,-1]
private theorem k62_6 : ClosedSkeleton12 w62_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket62 : List (List Int) := [w62_0,w62_1,w62_2,w62_3,w62_4,w62_5,w62_6]
private theorem cov62 : dfaShardWords suffix62 6 = bucket62 := by decide +kernel
theorem close62 (v : List Int) (hv : v ∈ dfaShardWords suffix62 6) : ClosedSkeleton12 v := by
  rw [cov62] at hv
  simp only [bucket62,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k62_0
  · exact hv.symm ▸ k62_1
  · exact hv.symm ▸ k62_2
  · exact hv.symm ▸ k62_3
  · exact hv.symm ▸ k62_4
  · exact hv.symm ▸ k62_5
  · exact hv.symm ▸ k62_6
#print axioms close62
end AK3.Cost13.Batch
