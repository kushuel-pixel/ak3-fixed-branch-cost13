import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix836 : List Int := [6,6,6,1,1,6]
private def w836_0 : List Int := [-6,1,-6,-6,-6,-1,6,6,6,1,1,6]
private theorem k836_0 : ClosedSkeleton12 w836_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w836_1 : List Int := [-6,1,6,6,6,-1,6,6,6,1,1,6]
private theorem k836_1 : ClosedSkeleton12 w836_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w836_2 : List Int := [-1,-6,1,1,1,1,6,6,6,1,1,6]
private theorem k836_2 : ClosedSkeleton12 w836_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w836_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w836_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w836_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w836_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w836_2 28 (by decide +kernel))
private def w836_3 : List Int := [-6,-6,-6,-1,-6,1,6,6,6,1,1,6]
private theorem k836_3 : ClosedSkeleton12 w836_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w836_4 : List Int := [6,6,6,-1,-6,1,6,6,6,1,1,6]
private theorem k836_4 : ClosedSkeleton12 w836_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w836_5 : List Int := [-6,-1,-6,-6,-6,1,6,6,6,1,1,6]
private theorem k836_5 : ClosedSkeleton12 w836_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w836_6 : List Int := [-6,-1,6,6,6,1,6,6,6,1,1,6]
private theorem k836_6 : ClosedSkeleton12 w836_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w836_7 : List Int := [-6,-6,-1,-1,-1,6,6,6,6,1,1,6]
private theorem k836_7 : ClosedSkeleton12 w836_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w836_8 : List Int := [-6,-6,1,1,1,6,6,6,6,1,1,6]
private theorem k836_8 : ClosedSkeleton12 w836_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w836_9 : List Int := [6,1,1,-6,1,6,6,6,6,1,1,6]
private theorem k836_9 : ClosedSkeleton12 w836_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w836_10 : List Int := [6,1,1,6,1,6,6,6,6,1,1,6]
private theorem k836_10 : ClosedSkeleton12 w836_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w836_11 : List Int := [-6,-1,6,1,6,6,6,6,6,1,1,6]
private theorem k836_11 : ClosedSkeleton12 w836_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket836 : List (List Int) := [w836_0,w836_1,w836_2,w836_3,w836_4,w836_5,w836_6,w836_7,w836_8,w836_9,w836_10,w836_11]
private theorem cov836 : dfaShardWords suffix836 6 = bucket836 := by decide +kernel
theorem close836 (v : List Int) (hv : v ∈ dfaShardWords suffix836 6) : ClosedSkeleton12 v := by
  rw [cov836] at hv
  simp only [bucket836,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k836_0
  · exact hv.symm ▸ k836_1
  · exact hv.symm ▸ k836_2
  · exact hv.symm ▸ k836_3
  · exact hv.symm ▸ k836_4
  · exact hv.symm ▸ k836_5
  · exact hv.symm ▸ k836_6
  · exact hv.symm ▸ k836_7
  · exact hv.symm ▸ k836_8
  · exact hv.symm ▸ k836_9
  · exact hv.symm ▸ k836_10
  · exact hv.symm ▸ k836_11
#print axioms close836
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix837 : List Int := [-1,-1,-1,-6,1,6]
private def w837_0 : List Int := [-6,1,-6,-6,-1,-1,-1,-1,-1,-6,1,6]
private theorem k837_0 : ClosedSkeleton12 w837_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w837_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w837_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w837_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w837_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w837_0 28 (by decide +kernel))
private def w837_1 : List Int := [-1,-6,-1,6,-1,-1,-1,-1,-1,-6,1,6]
private theorem k837_1 : ClosedSkeleton12 w837_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w837_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w837_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w837_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w837_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w837_1 28 (by decide +kernel))
private def w837_2 : List Int := [-6,-1,-1,-6,-6,-1,-1,-1,-1,-6,1,6]
private theorem k837_2 : ClosedSkeleton12 w837_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w837_3 : List Int := [6,6,-1,-1,6,-1,-1,-1,-1,-6,1,6]
private theorem k837_3 : ClosedSkeleton12 w837_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w837_4 : List Int := [-1,6,6,-1,6,-1,-1,-1,-1,-6,1,6]
private theorem k837_4 : ClosedSkeleton12 w837_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w837_5 : List Int := [-6,-6,1,-6,-1,-6,-1,-1,-1,-6,1,6]
private theorem k837_5 : ClosedSkeleton12 w837_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w837_6 : List Int := [6,1,-6,1,1,-6,-1,-1,-1,-6,1,6]
private theorem k837_6 : ClosedSkeleton12 w837_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w837_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w837_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w837_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w837_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w837_6 28 (by decide +kernel))
private def w837_7 : List Int := [1,1,-6,-1,-6,-6,-1,-1,-1,-6,1,6]
private theorem k837_7 : ClosedSkeleton12 w837_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w837_8 : List Int := [-1,-1,-1,-6,1,6,-1,-1,-1,-6,1,6]
private theorem k837_8 : ClosedSkeleton12 w837_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w837_9 : List Int := [1,1,1,-6,1,6,-1,-1,-1,-6,1,6]
private theorem k837_9 : ClosedSkeleton12 w837_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w837_10 : List Int := [-6,1,6,6,6,6,-1,-1,-1,-6,1,6]
private theorem k837_10 : ClosedSkeleton12 w837_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket837 : List (List Int) := [w837_0,w837_1,w837_2,w837_3,w837_4,w837_5,w837_6,w837_7,w837_8,w837_9,w837_10]
private theorem cov837 : dfaShardWords suffix837 6 = bucket837 := by decide +kernel
theorem close837 (v : List Int) (hv : v ∈ dfaShardWords suffix837 6) : ClosedSkeleton12 v := by
  rw [cov837] at hv
  simp only [bucket837,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k837_0
  · exact hv.symm ▸ k837_1
  · exact hv.symm ▸ k837_2
  · exact hv.symm ▸ k837_3
  · exact hv.symm ▸ k837_4
  · exact hv.symm ▸ k837_5
  · exact hv.symm ▸ k837_6
  · exact hv.symm ▸ k837_7
  · exact hv.symm ▸ k837_8
  · exact hv.symm ▸ k837_9
  · exact hv.symm ▸ k837_10
#print axioms close837
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix838 : List Int := [-6,-1,-1,-6,1,6]
private def w838_0 : List Int := [6,-1,-6,-1,-6,-1,-6,-1,-1,-6,1,6]
private theorem k838_0 : ClosedSkeleton12 w838_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w838_1 : List Int := [6,-1,6,-1,-6,-1,-6,-1,-1,-6,1,6]
private theorem k838_1 : ClosedSkeleton12 w838_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w838_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w838_1 10 (by decide +kernel))
  · rw [h]
    right; left
    change testPairs (readPairs w838_1 16 gates3 roots3) links3 = false
    have hp : readPairs w838_1 16 gates3 roots3 = [(code 48,code 25),(code 37,code 49),(code 34,code 39),(code 27,code 5),(code 31,code 11),(code 39,code 36),(code 34,code 36),(code 6,code 9),(code 26,code 19),(code 12,code 51),(code 25,code 41),(code 19,code 31),(code 26,code 31),(code 28,code 29),(code 48,code 4),(code 3,code 22),(code 36,code 59),(code 4,code 25)] := by decide +kernel
    rw [hp] <;> decide +kernel
  · rw [h]
    exact Or.inl (rejects_sound w838_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w838_1 28 (by decide +kernel))
private def w838_2 : List Int := [1,6,-1,-1,6,-1,-6,-1,-1,-6,1,6]
private theorem k838_2 : ClosedSkeleton12 w838_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w838_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w838_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w838_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w838_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w838_2 28 (by decide +kernel))
private def w838_3 : List Int := [-6,-6,1,6,6,-1,-6,-1,-1,-6,1,6]
private theorem k838_3 : ClosedSkeleton12 w838_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w838_4 : List Int := [6,-1,-1,-6,1,1,-6,-1,-1,-6,1,6]
private theorem k838_4 : ClosedSkeleton12 w838_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w838_5 : List Int := [-6,-1,-6,-1,-6,1,-6,-1,-1,-6,1,6]
private theorem k838_5 : ClosedSkeleton12 w838_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w838_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w838_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w838_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w838_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w838_5 28 (by decide +kernel))
private def w838_6 : List Int := [-1,6,1,1,-6,1,-6,-1,-1,-6,1,6]
private theorem k838_6 : ClosedSkeleton12 w838_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w838_7 : List Int := [1,6,1,1,6,1,-6,-1,-1,-6,1,6]
private theorem k838_7 : ClosedSkeleton12 w838_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w838_8 : List Int := [6,1,6,1,6,1,-6,-1,-1,-6,1,6]
private theorem k838_8 : ClosedSkeleton12 w838_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w838_9 : List Int := [-6,1,1,1,1,-6,-6,-1,-1,-6,1,6]
private theorem k838_9 : ClosedSkeleton12 w838_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w838_10 : List Int := [1,1,-6,1,1,-6,-6,-1,-1,-6,1,6]
private theorem k838_10 : ClosedSkeleton12 w838_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket838 : List (List Int) := [w838_0,w838_1,w838_2,w838_3,w838_4,w838_5,w838_6,w838_7,w838_8,w838_9,w838_10]
private theorem cov838 : dfaShardWords suffix838 6 = bucket838 := by decide +kernel
theorem close838 (v : List Int) (hv : v ∈ dfaShardWords suffix838 6) : ClosedSkeleton12 v := by
  rw [cov838] at hv
  simp only [bucket838,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k838_0
  · exact hv.symm ▸ k838_1
  · exact hv.symm ▸ k838_2
  · exact hv.symm ▸ k838_3
  · exact hv.symm ▸ k838_4
  · exact hv.symm ▸ k838_5
  · exact hv.symm ▸ k838_6
  · exact hv.symm ▸ k838_7
  · exact hv.symm ▸ k838_8
  · exact hv.symm ▸ k838_9
  · exact hv.symm ▸ k838_10
#print axioms close838
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix839 : List Int := [6,-1,-1,-6,1,6]
private def w839_0 : List Int := [-6,-6,-6,-6,-1,-1,6,-1,-1,-6,1,6]
private theorem k839_0 : ClosedSkeleton12 w839_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w839_1 : List Int := [-1,-6,-6,-6,-6,-1,6,-1,-1,-6,1,6]
private theorem k839_1 : ClosedSkeleton12 w839_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w839_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w839_1 10 (by decide +kernel))
  · rw [h]
    right; left
    change testPairs (readPairs w839_1 16 gates3 roots3) links3 = false
    have hp : readPairs w839_1 16 gates3 roots3 = [(code 29,code 19),(code 9,code 56),(code 7,code 14),(code 46,code 14),(code 12,code 15),(code 38,code 23),(code 49,code 4),(code 29,code 45),(code 1,code 55),(code 32,code 55),(code 3,code 15),(code 58,code 44),(code 9,code 39),(code 49,code 20),(code 40,code 33),(code 50,code 33),(code 27,code 15),(code 35,code 57)] := by decide +kernel
    rw [hp] <;> decide +kernel
  · rw [h]
    exact Or.inl (rejects_sound w839_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w839_1 28 (by decide +kernel))
private def w839_2 : List Int := [6,6,1,1,1,1,6,-1,-1,-6,1,6]
private theorem k839_2 : ClosedSkeleton12 w839_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w839_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w839_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w839_2 16 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w839_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w839_2 28 (by decide +kernel))
private def w839_3 : List Int := [1,1,6,6,1,1,6,-1,-1,-6,1,6]
private theorem k839_3 : ClosedSkeleton12 w839_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w839_4 : List Int := [-6,-1,6,1,-6,1,6,-1,-1,-6,1,6]
private theorem k839_4 : ClosedSkeleton12 w839_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w839_5 : List Int := [6,-1,-6,1,6,1,6,-1,-1,-6,1,6]
private theorem k839_5 : ClosedSkeleton12 w839_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w839_6 : List Int := [6,-1,6,1,6,1,6,-1,-1,-6,1,6]
private theorem k839_6 : ClosedSkeleton12 w839_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w839_7 : List Int := [-1,-1,-1,6,6,1,6,-1,-1,-6,1,6]
private theorem k839_7 : ClosedSkeleton12 w839_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w839_8 : List Int := [1,1,1,6,6,1,6,-1,-1,-6,1,6]
private theorem k839_8 : ClosedSkeleton12 w839_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w839_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w839_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w839_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w839_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w839_8 28 (by decide +kernel))
private def w839_9 : List Int := [1,6,1,6,-1,6,6,-1,-1,-6,1,6]
private theorem k839_9 : ClosedSkeleton12 w839_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w839_10 : List Int := [6,1,6,6,-1,6,6,-1,-1,-6,1,6]
private theorem k839_10 : ClosedSkeleton12 w839_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w839_11 : List Int := [-1,6,-1,-6,1,6,6,-1,-1,-6,1,6]
private theorem k839_11 : ClosedSkeleton12 w839_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w839_12 : List Int := [1,6,-1,6,1,6,6,-1,-1,-6,1,6]
private theorem k839_12 : ClosedSkeleton12 w839_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w839_13 : List Int := [-6,-1,-1,6,6,6,6,-1,-1,-6,1,6]
private theorem k839_13 : ClosedSkeleton12 w839_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket839 : List (List Int) := [w839_0,w839_1,w839_2,w839_3,w839_4,w839_5,w839_6,w839_7,w839_8,w839_9,w839_10,w839_11,w839_12,w839_13]
private theorem cov839 : dfaShardWords suffix839 6 = bucket839 := by decide +kernel
theorem close839 (v : List Int) (hv : v ∈ dfaShardWords suffix839 6) : ClosedSkeleton12 v := by
  rw [cov839] at hv
  simp only [bucket839,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k839_0
  · exact hv.symm ▸ k839_1
  · exact hv.symm ▸ k839_2
  · exact hv.symm ▸ k839_3
  · exact hv.symm ▸ k839_4
  · exact hv.symm ▸ k839_5
  · exact hv.symm ▸ k839_6
  · exact hv.symm ▸ k839_7
  · exact hv.symm ▸ k839_8
  · exact hv.symm ▸ k839_9
  · exact hv.symm ▸ k839_10
  · exact hv.symm ▸ k839_11
  · exact hv.symm ▸ k839_12
  · exact hv.symm ▸ k839_13
#print axioms close839
end AK3.Cost13.Batch
