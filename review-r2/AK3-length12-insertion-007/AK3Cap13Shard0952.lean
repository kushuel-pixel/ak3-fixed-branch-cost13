import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix952 : List Int := [1,6,-1,6,6,6]
private def w952_0 : List Int := [-6,1,1,1,1,1,1,6,-1,6,6,6]
private theorem k952_0 : ClosedSkeleton12 w952_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w952_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w952_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w952_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w952_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w952_0 28 (by decide +kernel))
private def w952_1 : List Int := [1,1,-6,1,1,1,1,6,-1,6,6,6]
private theorem k952_1 : ClosedSkeleton12 w952_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w952_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w952_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w952_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w952_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w952_1 28 (by decide +kernel))
private def w952_2 : List Int := [1,-6,-6,-6,1,-6,1,6,-1,6,6,6]
private theorem k952_2 : ClosedSkeleton12 w952_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w952_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w952_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w952_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w952_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w952_2 28 (by decide +kernel))
private def w952_3 : List Int := [1,6,6,6,1,-6,1,6,-1,6,6,6]
private theorem k952_3 : ClosedSkeleton12 w952_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w952_4 : List Int := [-1,6,-1,-1,-1,6,1,6,-1,6,6,6]
private theorem k952_4 : ClosedSkeleton12 w952_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w952_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w952_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w952_4 16 (by decide +kernel))
  · rw [h]
    right; left
    change testPairs (readPairs w952_4 22 gates3 roots3) links3 = false
    have hp : readPairs w952_4 22 gates3 roots3 = [(code 10,code 33),(code 4,code 46),(code 8,code 30),(code 20,code 19),(code 32,code 31),(code 54,code 53),(code 2,code 14),(code 39,code 32),(code 53,code 13),(code 56,code 4),(code 50,code 25),(code 21,code 47),(code 52,code 55),(code 19,code 50),(code 47,code 43),(code 45,code 39),(code 46,code 36),(code 17,code 8)] := by decide +kernel
    rw [hp] <;> decide +kernel
  · rw [h]
    exact Or.inl (rejects_sound w952_4 28 (by decide +kernel))
private def w952_5 : List Int := [-1,6,1,1,1,6,1,6,-1,6,6,6]
private theorem k952_5 : ClosedSkeleton12 w952_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w952_6 : List Int := [-6,-6,-6,-1,6,6,1,6,-1,6,6,6]
private theorem k952_6 : ClosedSkeleton12 w952_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w952_7 : List Int := [6,6,6,-1,6,6,1,6,-1,6,6,6]
private theorem k952_7 : ClosedSkeleton12 w952_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w952_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w952_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w952_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w952_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w952_7 28 (by decide +kernel))
def bucket952 : List (List Int) := [w952_0,w952_1,w952_2,w952_3,w952_4,w952_5,w952_6,w952_7]
private theorem cov952 : dfaShardWords suffix952 6 = bucket952 := by decide +kernel
theorem close952 (v : List Int) (hv : v ∈ dfaShardWords suffix952 6) : ClosedSkeleton12 v := by
  rw [cov952] at hv
  simp only [bucket952,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k952_0
  · exact hv.symm ▸ k952_1
  · exact hv.symm ▸ k952_2
  · exact hv.symm ▸ k952_3
  · exact hv.symm ▸ k952_4
  · exact hv.symm ▸ k952_5
  · exact hv.symm ▸ k952_6
  · exact hv.symm ▸ k952_7
#print axioms close952
end AK3.Cost13.Batch
