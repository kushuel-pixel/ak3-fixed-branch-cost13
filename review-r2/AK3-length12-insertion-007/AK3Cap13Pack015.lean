import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix63 : List Int := [1,1,1,6,-1,-1]
private def w63_0 : List Int := [1,6,6,1,1,1,1,1,1,6,-1,-1]
private theorem k63_0 : ClosedSkeleton12 w63_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w63_1 : List Int := [-1,-1,6,6,1,1,1,1,1,6,-1,-1]
private theorem k63_1 : ClosedSkeleton12 w63_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w63_2 : List Int := [-6,-1,6,-1,-6,1,1,1,1,6,-1,-1]
private theorem k63_2 : ClosedSkeleton12 w63_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    right; left
    change testPairs (readPairs w63_2 4 gates3 roots3) links3 = false
    have hp : readPairs w63_2 4 gates3 roots3 = [(code 17,code 28),(code 38,code 25),(code 54,code 26),(code 45,code 43),(code 53,code 31),(code 38,code 53),(code 54,code 37),(code 58,code 36),(code 21,code 48),(code 20,code 30),(code 47,code 25),(code 58,code 47),(code 21,code 6),(code 35,code 31),(code 17,code 34),(code 56,code 13),(code 8,code 36),(code 35,code 8)] := by decide +kernel
    rw [hp] <;> decide +kernel
  · rw [h]
    exact Or.inl (rejects_sound w63_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w63_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w63_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w63_2 28 (by decide +kernel))
private def w63_3 : List Int := [1,-6,-6,-6,-6,1,1,1,1,6,-1,-1]
private theorem k63_3 : ClosedSkeleton12 w63_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w63_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w63_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w63_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w63_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w63_3 28 (by decide +kernel))
private def w63_4 : List Int := [6,1,6,-1,6,1,1,1,1,6,-1,-1]
private theorem k63_4 : ClosedSkeleton12 w63_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w63_5 : List Int := [-6,-6,-6,-1,-1,-6,1,1,1,6,-1,-1]
private theorem k63_5 : ClosedSkeleton12 w63_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w63_6 : List Int := [6,6,6,-1,-1,-6,1,1,1,6,-1,-1]
private theorem k63_6 : ClosedSkeleton12 w63_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w63_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w63_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w63_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w63_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w63_6 28 (by decide +kernel))
private def w63_7 : List Int := [-6,-1,-6,-6,-1,-6,1,1,1,6,-1,-1]
private theorem k63_7 : ClosedSkeleton12 w63_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w63_8 : List Int := [-1,-6,1,6,1,-6,1,1,1,6,-1,-1]
private theorem k63_8 : ClosedSkeleton12 w63_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w63_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w63_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w63_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w63_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w63_8 28 (by decide +kernel))
private def w63_9 : List Int := [-1,-1,-6,-6,-6,-6,1,1,1,6,-1,-1]
private theorem k63_9 : ClosedSkeleton12 w63_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w63_10 : List Int := [6,1,-6,-6,-1,6,1,1,1,6,-1,-1]
private theorem k63_10 : ClosedSkeleton12 w63_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w63_11 : List Int := [-1,6,-1,6,1,6,1,1,1,6,-1,-1]
private theorem k63_11 : ClosedSkeleton12 w63_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w63_12 : List Int := [1,1,1,1,6,6,1,1,1,6,-1,-1]
private theorem k63_12 : ClosedSkeleton12 w63_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket63 : List (List Int) := [w63_0,w63_1,w63_2,w63_3,w63_4,w63_5,w63_6,w63_7,w63_8,w63_9,w63_10,w63_11,w63_12]
private theorem cov63 : dfaShardWords suffix63 6 = bucket63 := by decide +kernel
theorem close63 (v : List Int) (hv : v ∈ dfaShardWords suffix63 6) : ClosedSkeleton12 v := by
  rw [cov63] at hv
  simp only [bucket63,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k63_0
  · exact hv.symm ▸ k63_1
  · exact hv.symm ▸ k63_2
  · exact hv.symm ▸ k63_3
  · exact hv.symm ▸ k63_4
  · exact hv.symm ▸ k63_5
  · exact hv.symm ▸ k63_6
  · exact hv.symm ▸ k63_7
  · exact hv.symm ▸ k63_8
  · exact hv.symm ▸ k63_9
  · exact hv.symm ▸ k63_10
  · exact hv.symm ▸ k63_11
  · exact hv.symm ▸ k63_12
#print axioms close63
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix64 : List Int := [-6,1,1,6,-1,-1]
private def w64_0 : List Int := [-1,-6,-6,-6,1,1,-6,1,1,6,-1,-1]
private theorem k64_0 : ClosedSkeleton12 w64_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w64_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w64_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w64_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w64_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w64_0 28 (by decide +kernel))
private def w64_1 : List Int := [6,6,-1,6,1,1,-6,1,1,6,-1,-1]
private theorem k64_1 : ClosedSkeleton12 w64_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w64_2 : List Int := [-1,6,6,6,1,1,-6,1,1,6,-1,-1]
private theorem k64_2 : ClosedSkeleton12 w64_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w64_3 : List Int := [6,-1,-1,-1,-6,1,-6,1,1,6,-1,-1]
private theorem k64_3 : ClosedSkeleton12 w64_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w64_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w64_3 10 (by decide +kernel))
  · rw [h]
    right; left
    change testPairs (readPairs w64_3 16 gates3 roots3) links3 = false
    have hp : readPairs w64_3 16 gates3 roots3 = [(code 34,code 7),(code 0,code 55),(code 34,code 22),(code 27,code 5),(code 8,code 51),(code 29,code 11),(code 26,code 1),(code 0,code 33),(code 26,code 5),(code 12,code 51),(code 53,code 22),(code 49,code 41),(code 48,code 40),(code 0,code 14),(code 48,code 51),(code 3,code 22),(code 47,code 5),(code 9,code 59)] := by decide +kernel
    rw [hp] <;> decide +kernel
  · rw [h]
    exact Or.inl (rejects_sound w64_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w64_3 28 (by decide +kernel))
private def w64_4 : List Int := [6,1,1,1,-6,1,-6,1,1,6,-1,-1]
private theorem k64_4 : ClosedSkeleton12 w64_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w64_5 : List Int := [-1,-6,1,-6,-6,1,-6,1,1,6,-1,-1]
private theorem k64_5 : ClosedSkeleton12 w64_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w64_6 : List Int := [-6,-1,-1,-1,6,1,-6,1,1,6,-1,-1]
private theorem k64_6 : ClosedSkeleton12 w64_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w64_7 : List Int := [-6,1,1,1,6,1,-6,1,1,6,-1,-1]
private theorem k64_7 : ClosedSkeleton12 w64_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w64_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w64_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w64_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w64_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w64_7 28 (by decide +kernel))
private def w64_8 : List Int := [1,1,-6,1,6,1,-6,1,1,6,-1,-1]
private theorem k64_8 : ClosedSkeleton12 w64_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w64_9 : List Int := [6,-1,-1,6,-1,-6,-6,1,1,6,-1,-1]
private theorem k64_9 : ClosedSkeleton12 w64_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w64_10 : List Int := [1,-6,-1,-1,-6,-6,-6,1,1,6,-1,-1]
private theorem k64_10 : ClosedSkeleton12 w64_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w64_11 : List Int := [1,-6,1,1,-6,-6,-6,1,1,6,-1,-1]
private theorem k64_11 : ClosedSkeleton12 w64_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w64_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w64_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w64_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w64_11 22 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (rejects_sound w64_11 28 (by decide +kernel))
def bucket64 : List (List Int) := [w64_0,w64_1,w64_2,w64_3,w64_4,w64_5,w64_6,w64_7,w64_8,w64_9,w64_10,w64_11]
private theorem cov64 : dfaShardWords suffix64 6 = bucket64 := by decide +kernel
theorem close64 (v : List Int) (hv : v ∈ dfaShardWords suffix64 6) : ClosedSkeleton12 v := by
  rw [cov64] at hv
  simp only [bucket64,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k64_0
  · exact hv.symm ▸ k64_1
  · exact hv.symm ▸ k64_2
  · exact hv.symm ▸ k64_3
  · exact hv.symm ▸ k64_4
  · exact hv.symm ▸ k64_5
  · exact hv.symm ▸ k64_6
  · exact hv.symm ▸ k64_7
  · exact hv.symm ▸ k64_8
  · exact hv.symm ▸ k64_9
  · exact hv.symm ▸ k64_10
  · exact hv.symm ▸ k64_11
#print axioms close64
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix65 : List Int := [6,1,1,6,-1,-1]
private def w65_0 : List Int := [-6,-6,1,6,1,1,6,1,1,6,-1,-1]
private theorem k65_0 : ClosedSkeleton12 w65_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w65_1 : List Int := [-1,6,-1,-6,-6,1,6,1,1,6,-1,-1]
private theorem k65_1 : ClosedSkeleton12 w65_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w65_2 : List Int := [1,1,6,-1,6,1,6,1,1,6,-1,-1]
private theorem k65_2 : ClosedSkeleton12 w65_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w65_3 : List Int := [-1,-1,-1,-1,-1,6,6,1,1,6,-1,-1]
private theorem k65_3 : ClosedSkeleton12 w65_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w65_4 : List Int := [-6,1,1,6,-1,6,6,1,1,6,-1,-1]
private theorem k65_4 : ClosedSkeleton12 w65_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w65_5 : List Int := [1,-6,-1,-1,6,6,6,1,1,6,-1,-1]
private theorem k65_5 : ClosedSkeleton12 w65_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w65_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w65_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w65_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w65_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w65_5 28 (by decide +kernel))
private def w65_6 : List Int := [1,-6,1,1,6,6,6,1,1,6,-1,-1]
private theorem k65_6 : ClosedSkeleton12 w65_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w65_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w65_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w65_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w65_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w65_6 28 (by decide +kernel))
def bucket65 : List (List Int) := [w65_0,w65_1,w65_2,w65_3,w65_4,w65_5,w65_6]
private theorem cov65 : dfaShardWords suffix65 6 = bucket65 := by decide +kernel
theorem close65 (v : List Int) (hv : v ∈ dfaShardWords suffix65 6) : ClosedSkeleton12 v := by
  rw [cov65] at hv
  simp only [bucket65,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k65_0
  · exact hv.symm ▸ k65_1
  · exact hv.symm ▸ k65_2
  · exact hv.symm ▸ k65_3
  · exact hv.symm ▸ k65_4
  · exact hv.symm ▸ k65_5
  · exact hv.symm ▸ k65_6
#print axioms close65
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix66 : List Int := [-1,-6,1,6,-1,-1]
private def w66_0 : List Int := [1,-6,-1,6,-1,-1,-1,-6,1,6,-1,-1]
private theorem k66_0 : ClosedSkeleton12 w66_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w66_1 : List Int := [1,-6,1,6,-1,-1,-1,-6,1,6,-1,-1]
private theorem k66_1 : ClosedSkeleton12 w66_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w66_2 : List Int := [-1,6,6,1,6,-1,-1,-6,1,6,-1,-1]
private theorem k66_2 : ClosedSkeleton12 w66_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w66_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w66_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w66_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w66_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w66_2 28 (by decide +kernel))
private def w66_3 : List Int := [-1,6,-1,-1,-1,-6,-1,-6,1,6,-1,-1]
private theorem k66_3 : ClosedSkeleton12 w66_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w66_4 : List Int := [-1,6,1,1,1,-6,-1,-6,1,6,-1,-1]
private theorem k66_4 : ClosedSkeleton12 w66_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w66_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w66_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w66_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w66_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w66_4 28 (by decide +kernel))
private def w66_5 : List Int := [-1,-6,-1,-1,-1,6,-1,-6,1,6,-1,-1]
private theorem k66_5 : ClosedSkeleton12 w66_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w66_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w66_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w66_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w66_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w66_5 28 (by decide +kernel))
private def w66_6 : List Int := [-1,-1,-1,-6,-1,6,-1,-6,1,6,-1,-1]
private theorem k66_6 : ClosedSkeleton12 w66_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w66_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w66_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w66_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w66_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w66_6 28 (by decide +kernel))
private def w66_7 : List Int := [1,1,1,-6,-1,6,-1,-6,1,6,-1,-1]
private theorem k66_7 : ClosedSkeleton12 w66_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w66_8 : List Int := [-1,-6,1,1,1,6,-1,-6,1,6,-1,-1]
private theorem k66_8 : ClosedSkeleton12 w66_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w66_9 : List Int := [-6,-1,6,6,6,6,-1,-6,1,6,-1,-1]
private theorem k66_9 : ClosedSkeleton12 w66_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket66 : List (List Int) := [w66_0,w66_1,w66_2,w66_3,w66_4,w66_5,w66_6,w66_7,w66_8,w66_9]
private theorem cov66 : dfaShardWords suffix66 6 = bucket66 := by decide +kernel
theorem close66 (v : List Int) (hv : v ∈ dfaShardWords suffix66 6) : ClosedSkeleton12 v := by
  rw [cov66] at hv
  simp only [bucket66,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k66_0
  · exact hv.symm ▸ k66_1
  · exact hv.symm ▸ k66_2
  · exact hv.symm ▸ k66_3
  · exact hv.symm ▸ k66_4
  · exact hv.symm ▸ k66_5
  · exact hv.symm ▸ k66_6
  · exact hv.symm ▸ k66_7
  · exact hv.symm ▸ k66_8
  · exact hv.symm ▸ k66_9
#print axioms close66
end AK3.Cost13.Batch
